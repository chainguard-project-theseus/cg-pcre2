//! Seeds from the inputs the consumer tests and workloads use
//! (`tests/consumers/`, `bench/consumers/`, #1574): what real programs send.
//!
//! Each source is a file the consumer's run reads: its patterns, with the
//! compile options that consumer passes (as its file's header or README
//! describes them), and its subjects where the same directory has them.
//! Each pattern is seeded with two subjects from its consumer's list,
//! taken in turn (pattern n gets subjects n and n + 1), or with an empty
//! subject where there is no list. Match options and the rest of the
//! header stay at their defaults; the fuzzer mutates them.
//!
//! [`seed::all`](crate::seed::all) adds these to the testinput seeds, so
//! `ci/fuzz.sh`, `ci/fuzz-diff.sh` and `ci/fuzz-abi.sh` start from them.

use std::path::{Path, PathBuf};

use cg_pcre2::options::{
    ANCHORED, CASELESS, DOLLAR_ENDONLY, DOTALL, EXTENDED, MATCH_INVALID_UTF, MULTILINE, UNGREEDY,
    UTF,
};

/// The repository root: the fuzz crate's parent.
fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("..")
}

/// The file's lines, without blank lines and `#` comments; none when it
/// cannot be read.
fn lines(rel: &str) -> Vec<String> {
    let Ok(text) = std::fs::read(root().join(rel)) else {
        return Vec::new();
    };
    String::from_utf8_lossy(&text)
        .lines()
        .filter(|l| !l.trim().is_empty() && !l.starts_with('#'))
        .map(str::to_owned)
        .collect()
}

/// Tab-separated field `n` of each line.
fn field(lines: &[String], n: usize) -> Vec<String> {
    lines
        .iter()
        .filter_map(|l| l.split('\t').nth(n).map(str::to_owned))
        .collect()
}

/// The text between each `open` and the next `close` after it.
fn between(text: &str, open: &str, close: char) -> Vec<String> {
    let mut out = Vec::new();
    let mut rest = text;
    while let Some(i) = rest.find(open) {
        rest = &rest[i + open.len()..];
        let Some(j) = rest.find(close) else { break };
        out.push(rest[..j].to_owned());
        rest = &rest[j + 1..];
    }
    out
}

/// One consumer's patterns (with their options) and subjects.
struct Source {
    patterns: Vec<(u32, String)>,
    subjects: Vec<String>,
}

impl Source {
    fn with(options: u32, patterns: Vec<String>, subjects: Vec<String>) -> Self {
        Source {
            patterns: patterns.into_iter().map(|p| (options, p)).collect(),
            subjects,
        }
    }

    fn seeds(&self, out: &mut Vec<Vec<u8>>) {
        for (n, (options, pattern)) in self.patterns.iter().enumerate() {
            if self.subjects.is_empty() {
                out.extend(crate::encode(*options, 0, pattern.as_bytes(), b""));
                continue;
            }
            for k in 0..2 {
                let subject = &self.subjects[(n + k) % self.subjects.len()];
                out.extend(crate::encode(
                    *options,
                    0,
                    pattern.as_bytes(),
                    subject.as_bytes(),
                ));
            }
        }
    }
}

/// The smart case of journalctl and tig: caseless unless the pattern has
/// an upper-case letter.
fn smart_case(pattern: &str) -> u32 {
    if pattern.chars().any(char::is_uppercase) {
        0
    } else {
        CASELESS
    }
}

/// What a `/regex/flags` flag letter does to the compile options.
enum Flag {
    Toggle(u32),
    Set(u32),
    Ignored,
}

/// postfix's `pcre:` table flags (`pcre_table(5)`): `i` toggles the
/// default CASELESS; `U` is UNGREEDY, `A` ANCHORED and `E`
/// DOLLAR_ENDONLY.
fn postfix_flag(c: char) -> Flag {
    match c {
        'i' => Flag::Toggle(CASELESS),
        'm' => Flag::Set(MULTILINE),
        's' => Flag::Set(DOTALL),
        'x' => Flag::Set(EXTENDED),
        'A' => Flag::Set(ANCHORED),
        'E' => Flag::Set(DOLLAR_ENDONLY),
        'U' => Flag::Set(UNGREEDY),
        _ => Flag::Ignored,
    }
}

/// suricata's `pcre:` modifiers: the PCRE ones (`G` is UNGREEDY); its
/// buffer modifiers (`U`, `R`, `B`, ...) set no option.
fn suricata_flag(c: char) -> Flag {
    match c {
        'i' => Flag::Set(CASELESS),
        'm' => Flag::Set(MULTILINE),
        's' => Flag::Set(DOTALL),
        'x' => Flag::Set(EXTENDED),
        'A' => Flag::Set(ANCHORED),
        'E' => Flag::Set(DOLLAR_ENDONLY),
        'G' => Flag::Set(UNGREEDY),
        _ => Flag::Ignored,
    }
}

/// A `/regex/flags` pattern at the start of `text` (after a leading `!`):
/// the options its flags give from `base`, and the regex. The regex ends
/// at the first unescaped `/` followed by flag letters only, up to a blank
/// or the end, so it may hold blanks and slashes.
fn slashed(text: &str, base: u32, flag: fn(char) -> Flag) -> Option<(u32, String)> {
    let text = text.trim_start();
    let text = text.strip_prefix('!').unwrap_or(text).strip_prefix('/')?;
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            i += 2;
            continue;
        }
        if bytes[i] == b'/' {
            let rest = &text[i + 1..];
            let flags = rest.split(char::is_whitespace).next().unwrap_or("");
            if flags.chars().all(|c| c.is_ascii_alphabetic()) {
                let mut options = base;
                for c in flags.chars() {
                    match flag(c) {
                        Flag::Toggle(b) => options ^= b,
                        Flag::Set(b) => options |= b,
                        Flag::Ignored => {}
                    }
                }
                return Some((options, text[..i].to_owned()));
            }
        }
        i += 1;
    }
    None
}

/// `line` without its `"..."` spans.
fn unquoted(line: &str) -> String {
    line.split('"').step_by(2).collect()
}

/// The regexes a lighttpd configuration compiles (its README): each key
/// of a `url.rewrite*` or `url.redirect*` list (a quoted string before
/// `=>`, the list running from `= (` to its `)`, over lines), and each
/// `=~` or `!~` condition's operand.
fn lighttpd_regexes(conf: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut in_list = false;
    for l in conf.lines() {
        let t = l.trim_start();
        if t.starts_with('#') {
            continue;
        }
        if t.starts_with("url.rewrite") || t.starts_with("url.redirect") {
            in_list = true;
        }
        for op in ["=~ \"", "!~ \""] {
            if let Some(i) = t.find(op) {
                out.extend(
                    between(&t[i + op.len() - 1..], "\"", '"')
                        .into_iter()
                        .take(1),
                );
            }
        }
        if in_list {
            let mut rest = t;
            while let Some(i) = rest.find('"') {
                let Some(j) = rest[i + 1..].find('"') else {
                    break;
                };
                let key = &rest[i + 1..i + 1 + j];
                rest = &rest[i + j + 2..];
                if rest.trim_start().starts_with("=>") {
                    out.push(key.to_owned());
                }
            }
            if unquoted(t).contains(')') {
                in_list = false;
            }
        }
    }
    out
}

/// The sources; a consumer whose cases carry their own subjects writes
/// its seeds into `direct`.
fn sources(direct: &mut Vec<Vec<u8>>) -> Vec<Source> {
    let mut out = Vec::new();

    // grep -P (bench): pcresearch.c compiles with PCRE2_DOLLAR_ENDONLY, in
    // the C locale here; the subject is a line of genlog.awk's log.
    let log = vec![
        "2026-11-01T10:00:00 host sshd[42]: connection timed out status=503 failed".to_owned(),
        "2026-11-01T10:00:01 host nginx[7]: GET /api status=200 bytes=512".to_owned(),
    ];
    out.push(Source::with(
        DOLLAR_ENDONLY,
        field(&lines("bench/consumers/grep/patterns.txt"), 1),
        log.clone(),
    ));

    // git grep -P (bench): no options in the C locale; in C.UTF-8 git adds
    // PCRE2_UTF and PCRE2_MATCH_INVALID_UTF.
    let git = field(&lines("bench/consumers/git-grep/patterns.txt"), 1);
    let source = vec![
        "EXPORT_SYMBOL_GPL(kmalloc_trace);".to_owned(),
        "#include <linux/slab.h> /* caf\u{e9} */".to_owned(),
    ];
    out.push(Source::with(0, git.clone(), source.clone()));
    out.push(Source::with(UTF | MATCH_INVALID_UTF, git, source));

    // journalctl --grep (bench and tests): no PCRE2_UTF, smart case unless
    // the case column says yes (sensitive) or no (caseless).
    let journal = field(&lines("tests/consumers/systemd/messages.txt"), 1);
    let mut systemd = Source::with(0, Vec::new(), journal.clone());
    for p in field(&lines("bench/consumers/systemd/patterns.txt"), 1) {
        systemd.patterns.push((smart_case(&p), p));
    }
    for l in lines("tests/consumers/systemd/patterns.txt") {
        let f: Vec<&str> = l.splitn(3, '\t').collect();
        if f.len() < 3 || f[0].starts_with("bytes-") {
            continue;
        }
        let options = match f[1] {
            "yes" => 0,
            "no" => CASELESS,
            _ => smart_case(f[2]),
        };
        systemd.patterns.push((options, f[2].to_owned()));
    }
    out.push(systemd);

    // apache2 mod_rewrite (bench): ap_regcomp's PCRE2_DOTALL, and NC for
    // PCRE2_CASELESS; the workload's paths.
    let mut apache = Source::with(0, Vec::new(), lines("bench/consumers/apache2/paths.txt"));
    for l in lines("bench/consumers/apache2/rules.txt") {
        let f: Vec<&str> = l.split('\t').collect();
        let (regex, flags) = match f.first() {
            Some(&"RewriteCond") if f.len() > 2 => (f[2], f.get(3)),
            Some(&"RewriteRule") if f.len() > 1 => (f[1], f.get(2)),
            _ => continue,
        };
        let nc = flags.is_some_and(|x| x.split(',').any(|x| x == "NC"));
        apache
            .patterns
            .push((DOTALL | if nc { CASELESS } else { 0 }, regex.to_owned()));
    }
    out.push(apache);

    // haproxy (bench): routes with no options, on the workload's paths.
    out.push(Source::with(
        0,
        field(&lines("bench/consumers/haproxy/routes.txt"), 0),
        lines("bench/consumers/haproxy/paths.txt"),
    ));

    // nginx (bench): `~*` is PCRE2_CASELESS.
    let mut nginx = Source::with(0, Vec::new(), lines("bench/consumers/nginx/paths.txt"));
    for l in lines("bench/consumers/nginx/routes.txt") {
        if let Some((m, regex)) = l.split_once('\t') {
            nginx
                .patterns
                .push((if m == "~*" { CASELESS } else { 0 }, regex.to_owned()));
        }
    }
    out.push(nginx);

    // varnish (bench): the VCL's `~ "..."` regexes, on the User-Agent and
    // path fields of its requests.
    let vcl = std::fs::read_to_string(root().join("bench/consumers/varnish/bench.vcl"))
        .unwrap_or_default();
    let requests = lines("bench/consumers/varnish/requests.txt");
    let mut agents = field(&requests, 1);
    agents.extend(field(&requests, 0));
    out.push(Source::with(0, between(&vcl, "~ \"", '"'), agents));

    // suricata (bench): each rule's pcre:"/.../flags", on HTTP URIs.
    let mut suricata = Source::with(
        0,
        Vec::new(),
        vec![
            "/index.php?id=1 union all select 1,2".to_owned(),
            "/download?file=../../etc/passwd".to_owned(),
        ],
    );
    for l in lines("bench/consumers/suricata/http.rules") {
        for p in between(&l, "pcre:\"", '"') {
            suricata.patterns.extend(slashed(&p, 0, suricata_flag));
        }
    }
    out.push(suricata);

    // gdal's regexp() (tests): SUBJECT<TAB>PATTERN, no options; each case
    // keeps its own subject.
    for l in lines("tests/consumers/gdal/regexp-cases.txt") {
        if let Some((subject, pattern)) = l.split_once('\t') {
            direct.extend(crate::encode(0, 0, pattern.as_bytes(), subject.as_bytes()));
        }
    }

    // tig's search (tests): ID<TAB>IGNORE-CASE<TAB>PATTERN through the POSIX
    // wrapper (REG_ICASE is PCRE2_CASELESS); `<LT>` spells `<`.
    let mut tig = Source::with(
        0,
        Vec::new(),
        vec!["Commit 10 E Thor Ren\u{e9} Max Power v1.0".to_owned()],
    );
    for l in lines("tests/consumers/tig/cases.txt") {
        let f: Vec<&str> = l.splitn(3, '\t').collect();
        if f.len() < 3 {
            continue;
        }
        let p = f[2].replace("<LT>", "<");
        let options = match f[1] {
            "yes" => CASELESS,
            "smart-case" => smart_case(&p),
            _ => 0,
        };
        tig.patterns.push((options, p));
    }
    out.push(tig);

    // postfix pcre: tables (tests): /regex/flags, caseless unless `i`; the
    // differential's keys.
    let mut postfix = Source::with(
        0,
        Vec::new(),
        field(&lines("tests/consumers/postfix/keys.txt"), 1),
    );
    // Rules, and the conditions of `if /.../` and `if !/.../` blocks.
    for l in lines("tests/consumers/postfix/table.pcre") {
        let rule = l.trim_start();
        let rule = rule.strip_prefix("if ").unwrap_or(rule);
        postfix
            .patterns
            .extend(slashed(rule, CASELESS, postfix_flag));
    }
    out.push(postfix);

    // syslog-ng (tests): the regexes of match(), subst() and regexp-parser
    // statements (single-quoted, no escapes), on its messages.
    let mut regexes = Vec::new();
    for l in field(&lines("tests/consumers/syslog-ng/cases.txt"), 1) {
        for open in ["match('", "subst('", "patterns('"] {
            regexes.extend(between(&l, open, '\''));
        }
    }
    out.push(Source::with(
        0,
        regexes,
        lines("tests/consumers/syslog-ng/messages.txt"),
    ));

    // lighttpd (tests): every regex its configuration compiles, with
    // PCRE2_UTF, on the differential's targets.
    let light = lighttpd_regexes(
        &std::fs::read_to_string(root().join("tests/consumers/lighttpd/differential.conf"))
            .unwrap_or_default(),
    );
    let targets: Vec<String> = lines("tests/consumers/lighttpd/differential.txt")
        .iter()
        .filter_map(|l| l.split_whitespace().nth(2).map(str::to_owned))
        .collect();
    out.push(Source::with(UTF, light, targets));

    // semgrep (tests): pattern-regex and metavariable regex values.
    let rules = lines("tests/consumers/semgrep/rules.yaml");
    let mut semgrep = Vec::new();
    for l in &rules {
        let t = l.trim_start();
        for key in ["pattern-regex: '", "regex: '"] {
            if let Some(v) = t.strip_prefix(key).and_then(|v| v.strip_suffix('\'')) {
                semgrep.push(v.replace("''", "'"));
            }
        }
    }
    out.push(Source::with(0, semgrep, Vec::new()));
    out
}

/// Every consumer seed.
pub fn seeds() -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for s in sources(&mut out) {
        s.seeds(&mut out);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each source gives patterns, so a moved or reformatted file fails
    /// here instead of silently dropping its seeds.
    #[test]
    fn every_source_gives_patterns() {
        let mut direct = Vec::new();
        let sources = sources(&mut direct);
        for (i, s) in sources.iter().enumerate() {
            assert!(!s.patterns.is_empty(), "source {i} has no patterns");
        }
        assert!(direct.len() > 100, "gdal: {} cases", direct.len());
        assert!(seeds().len() > 500, "{} seeds", seeds().len());
    }

    #[test]
    fn slashed_flags() {
        let p = |t| slashed(t, CASELESS, postfix_flag);
        assert_eq!(p("/a+b/i  OK"), Some((0, "a+b".to_owned())));
        assert_eq!(
            p("/^a.*b/U x"),
            Some((CASELESS | UNGREEDY, "^a.*b".to_owned()))
        );
        assert_eq!(
            p("/^(a)$/A x"),
            Some((CASELESS | ANCHORED, "^(a)$".to_owned()))
        );
        assert_eq!(
            p("/^ hello \\s+ (world|there) $/x      extended $1"),
            Some((
                CASELESS | EXTENDED,
                "^ hello \\s+ (world|there) $".to_owned()
            ))
        );
        assert_eq!(
            p("!/\\.(com|org)$/   unusual"),
            Some((CASELESS, "\\.(com|org)$".to_owned()))
        );
        assert_eq!(p("/a\\/b/   x"), Some((CASELESS, "a\\/b".to_owned())));
        assert_eq!(p("a/"), None);
        let s = |t| slashed(t, 0, suricata_flag);
        assert_eq!(
            s("/a/smG"),
            Some((DOTALL | MULTILINE | UNGREEDY, "a".to_owned()))
        );
        assert_eq!(s("/a/Ui"), Some((CASELESS, "a".to_owned())));
    }

    /// Every regex of the lighttpd configuration is a seed: each `=>` key
    /// of a `url.*` list and each condition.
    #[test]
    fn lighttpd_regexes_all_seed() {
        let conf =
            std::fs::read_to_string(root().join("tests/consumers/lighttpd/differential.conf"))
                .unwrap();
        let got = lighttpd_regexes(&conf);
        for want in [
            "^/f/(.*)$",
            "^/rr/x(.*)$",
            "^/rr/$",
            "^/c/[a-z]+/(\\d+)$",
            "^/c/[a-z]+/deep/(.*)$",
            "^/h/(.*)$",
            "^/(c|r|w|f|rr|h|deny|many|u)/",
            "^/r/(\\d+)/(\\w+)$",
            "^/r/case/(?i)MiXeD$",
            "^/r/esc/\\Q.*+?\\E$",
            "^/w/n/(\\d{3})$",
            "^/w/q/([^?]*)\\?(?:.*)$",
            "",
        ] {
            assert!(got.iter().any(|g| g == want), "{want:?} missing");
        }
        // The conditions, plus every `=>` but those of the server,
        // mimetype and setenv lists.
        let conditions = conf.matches("=~ \"").count() + conf.matches("!~ \"").count();
        let keys: usize = conf
            .lines()
            .map(str::trim_start)
            .filter(|l| {
                !l.starts_with('#')
                    && !l.starts_with("server.")
                    && !l.starts_with("mimetype.")
                    && !l.starts_with("setenv.")
            })
            .map(|l| l.matches("=>").count())
            .sum();
        assert_eq!(got.len(), conditions + keys);
    }

    /// Every rule of the postfix table is a seed, flags and all.
    #[test]
    fn postfix_rules_all_seed() {
        let rules = lines("tests/consumers/postfix/table.pcre")
            .iter()
            .filter(|l| l.trim_start().starts_with(['/', '!']) || l.starts_with("if "))
            .count();
        let mut direct = Vec::new();
        let got = sources(&mut direct)
            .into_iter()
            .find(|s| s.patterns.iter().any(|(_, p)| p == "^postmaster@"))
            .map_or(0, |s| s.patterns.len());
        assert_eq!(got, rules);
    }

    /// The seeds pass the engine target's own check.
    #[test]
    fn seeds_pass() {
        for s in seeds() {
            crate::check(&s);
        }
    }
}
