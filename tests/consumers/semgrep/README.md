# semgrep

semgrep's regex rules on cg-pcre2's `libpcre2-8.so.0`. semgrep's OCaml
engine (`osemgrep`, also installed as `semgrep-core`) reaches libpcre2-8
through pcre2-ocaml: 22 imports, among them `set_callout`,
`match_context_copy`, `dfa_match`, `maketables` and `set_depth_limit`.
`pattern-regex`, `pattern-not-regex` and `metavariable-regex` compile and
match with it.

- **Mode:** a differential, with Wolfi's prebuilt binary. Wolfi ships
  `semgrep` but has no `semgrep.yaml` on wolfi-dev/os main to build from,
  and building it needs an OCaml/opam toolchain the dev image lacks.
  semgrep's own test suite is not in the APK.
- **Version:** semgrep 1.185.0, Wolfi's `semgrep` package (1.185.0-r6),
  installed through `packages`. `run.sh` prints `semgrep --version` and
  checks that `osemgrep` has `NEEDED libpcre2-8.so.0`.
- **The differential:** `rules.yaml` holds 20 rules, each a test id: 15
  `pattern-regex` rules (in `languages: [regex]`, and one in a Python
  rule; one with `pattern-not-regex`) and 5 `metavariable-regex` rules
  over Python and JavaScript. They cover literals, caseless alternation,
  classes and bounded repeats, multiline anchors, word boundaries,
  nested groups, named groups (as metavariables in the message),
  backreferences, lookbehind and negative lookahead, dotall with a lazy
  quantifier, Unicode properties and caseless matching, atomic groups
  and possessive quantifiers, `\K`, and `(?*...)`, which only PCRE2
  accepts. `run.sh` scans `fixtures/` (`app.py`, `page.js`, `notes.txt`)
  offline with `semgrep scan --config rules.yaml --json --jobs 1`, once on
  the system libpcre2-8 and once on cg-pcre2, normalizes each JSON output
  with `normalize.py` (results by rule, path and range, with the message;
  errors; the scanned paths; no timings), and compares them rule by rule.
  A rule whose lines differ is a failing id; a difference in errors that
  name no rule is `errors`. Every rule must have a result, and no rule an
  error, on the system library, so a rule that silently stopped matching
  cannot pass.
- **Proof:** `loaded` on the scan.
- **Left out:** semgrep's language parsers and its pattern matching
  without regexes, which do not use libpcre2-8, and the registry rules
  (they need the network).
- **Time:** the check's `semgrep` instance (`medium`) takes 1m 2s,
  building cg-pcre2 and installing the package included. Far inside its 20
  minutes, so the CI instance runs everything and needs no subset.
- **Packages:** `semgrep` and `binutils` (`readelf`).

`expected-failures.txt` is empty: every rule gives the same results on
cg-pcre2 (44 results, no errors).
