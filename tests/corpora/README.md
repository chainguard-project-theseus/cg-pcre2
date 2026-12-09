# tests/corpora

Real-world pattern corpora for differential testing (design 8).
`ci/corpora.sh` fetches pinned sources, extracts
their patterns and writes them, with generated subjects, as pcre2test
input. `ci/conformance.sh differential` runs those files through pcre2test
against both libraries, and the fuzzers' seed writers read them with
`cg-pcre2-testdata`. Every CI fuzzing check runs `ci/corpora.sh` in a step
before it fuzzes. Nothing here is vendored: the sources are fetched into
`target/corpora/cache/`.

```sh
make run CMD='sh ci/corpora.sh'                        # write the files
make run CMD='sh ci/corpora.sh --check'                # write, then check them
make run CMD='sh ci/corpora.sh --with-suricata'        # never in CI
```

## Format (the contract)

- `ci/corpora.sh` writes `$CG_PCRE2_CORPORA/testinput-<source>` and
  `$CG_PCRE2_CORPORA/testinput-<source>-errors`, one pair per source.
  `CG_PCRE2_CORPORA` defaults to `target/corpora`.
- `testinput-<source>` holds the patterns Wolfi's libpcre2-8 10.49
  compiles, as pcre2test pattern lines `/.../<modifiers>`, each followed by
  its subject lines and a blank line. Subject lines are indented by four
  spaces, as in upstream's testinput files.
- `testinput-<source>-errors` holds the patterns libpcre2 refuses to
  compile, one `/.../<modifiers>` line each, separated by blank lines, with
  no subjects. Compile-error parity (code and offset) is worth testing too.
- Each file starts with `# ` comment lines naming the source and its
  licence. There is nothing else in it, and nothing that pcre2test refuses:
  `--check` proves that.
- A `/` in a pattern is written `\/`. pcre2test passes the pattern on as
  written, and PCRE2 reads `\/` as `/`. Patterns where that would change the
  meaning are dropped (below).
- The output is deterministic: it depends only on the pinned sources, so
  two runs write the same bytes (`cmp`), and a warm cache needs no network.

## Sources

`sources.txt` has one line per fetched file: name, URL, SHA-256, licence
and extractor. A source may have several lines; they all name the same
extractor. `ci/corpora.sh` fetches with `ci/consumers.sh fetch`, so a
cached file is used only while its SHA-256 matches, and a mismatch fails
the run and keeps no file (neither the download nor the source's
testinput files).

| source | pin | licence | patterns (refused) | modifiers |
|---|---|---|---:|---|
| `crs` | OWASP CRS v4.30.0 (minimal release tarball): `SecRule` `@rx` operators in `rules/*.conf*` and `crs-setup.conf.example` | Apache-2.0 | 297 (0) | `dotall,multiline`, libmodsecurity v3's options for `@rx` |
| `suricata` | Emerging Threats Open for Suricata 7.0.3, ruleset 11317: `pcre:` keywords in `rules/*.rules`, enabled or not | BSD-3-Clause, GPL-2.0 (by SID range) | 6553 (1) | PCRE flag letters `i s m x A E G`; Suricata's own letters (`R`, `U`, `P`, `H`, ...) dropped |
| `routing` | Symfony v8.1.9 (`RouteCompilerTest.php`, the compiled matcher fixtures, `Requirement.php`) and Laravel v13.38.0 (route constraints, `RoutingRouteTest.php`) | MIT | 69 (1) | PHP's preg flags: `sD` is `dotall,dollar_endonly`, `u` is `utf,ucp`, `i` is `caseless`, ... |
| `nginx` | nginx-tests at 866000fb (`location ~`/`~*` in `*.t`) and ingress-nginx controller-v1.15.1 (the location regexes its template tests expect) | BSD-2-Clause, Apache-2.0 | 22 (0) | none for `~`, `caseless` for `~*` |
| `rebar` | rebar at 463d00f3: `benchmarks/definitions/**.toml` | Unlicense or MIT | 979 (15) | `utf,ucp,match_invalid_utf` for `unicode = true` and `caseless` for `case-insensitive = true`, as rebar's pcre2 engine sets them |

Each extractor's header comment says exactly what it reads and how it maps
the consumer's flag syntax. In short:

- **crs** (`crs.sh`, `crs.awk`): continuation lines are joined, and the
  operator is the second `SecRule` argument (`@rx`, `!@rx` or ModSecurity's
  implicit `@rx`). Patterns with a `%{...}` macro are skipped. Inline flags
  (`(?i)`) stay in the pattern. `t:lowercase` lowercases the subjects,
  because ModSecurity lowercases the input before matching.
- **suricata** (`suricata.sh`, `suricata.awk`): `pcre:"/REGEX/FLAGS"`, with
  the regex kept as written. Suricata's automatic `PCRE2_NO_AUTO_CAPTURE`
  is not mapped.
- **routing** (`routing.sh`, `routing.awk`): PHP string expressions are
  decoded as PHP would decode them. Compiled Symfony regexes
  (`{^...}FLAGS`) are taken whole. Requirements (Symfony `Requirement`
  constants, Laravel `->where()` and `where*()` constraints) are wrapped
  the way `RouteCompiler` wraps a path variable.
- **nginx** (`nginx.sh`, `nginx.awk`): the argument after `location ~` or
  `~*`, unquoted the way nginx's configuration parser unquotes it.
- **rebar** (`rebar.sh`, `rebar.awk`): `regex` as a string, an array or a
  table (`patterns`, or `path` with `per-line`, `literal`, `prepend` and
  `append`). A `per-line = "pattern"` file gives its first 100 lines
  only, because the English dictionaries have 123,115.

Most rebar refusals are Rust regex syntax (`\u{...}`, `\p{gcb=...}`, class
set operations) and the dictionary alternations that exceed libpcre2's
compiled size limit. That is useful compile-error parity input.

### Suricata ET Open stays local

Architecture question Q12 (design 11) is still open. ET Open mixes the
BSD-licensed Emerging Threats rules with GPL-2.0 rules, and its terms for
use in a public CI corpus have not been checked. Until Q12 is answered,
the Suricata corpus runs only by hand (`make run`).
It is written only with `--with-suricata`, and no CI check passes that
flag.

ET Open publishes only its current ruleset, so the pinned SHA-256 goes
stale whenever ET publishes a new one. A cold-cache `--with-suricata` run
then fails with a SHA-256 mismatch, as it should. To re-pin, download
`emerging.rules.tar.gz`, record its SHA-256 and the ruleset version
(`version.txt` next to it) in `sources.txt` and in the table above, and
rerun. A warm cache keeps working with the old pin.

## Subjects

Each pattern gets a few subjects, made deterministically from the pattern
(`generate.awk`):

- its literal runs, joined. A run is the text the pattern matches
  literally (escaped punctuation, `\xhh`, `\Q...\E`), split at classes,
  groups, alternation and other escapes. A unit made optional by `?`, `*`
  or `{0,...}` is left out;
- that string with one character of each of the first three runs mutated
  (`a` to `b`, `9` to `0`, punctuation to `_`);
- the empty string;
- the first run repeated up to 4 KiB, written with pcre2test's
  `\[...]{n}`;
- for CRS, also the lines of `subjects-http.txt`: request lines, headers,
  bodies and common attack strings written for this repository.

Every subject is at most 4 KiB. A UTF-8 character is never split, so
subjects of `utf` patterns are valid UTF-8.

## Limits and drops

Each file keeps at most 20,000 patterns, in source order. Dropped, and
counted in `ci/corpora.sh`'s output:

- exact duplicates (the same pattern line);
- patterns with control characters other than tab, because pcre2test
  reads one line per pattern;
- patterns ending in an odd number of backslashes, which pcre2test would
  continue onto the next line;
- patterns containing both `\Q` and `/`, where `\/` would change the
  meaning;
- for rebar, multi-line patterns, unless they are `(?x)` patterns
  without `#`, whose lines are joined with spaces.

## How a run works

1. Build upstream's `pcre2test`: the 10.49 release's `pcre2test.c`,
   unpatched, with `tests/upstream/config.h`, against Wolfi's `pcre2.h` and
   `/usr/lib/libpcre2-8.so.0`. The release tarball is fetched and verified
   like a source. The run checks that `pcre2test -C` reports libpcre2
   10.49, not cg-pcre2.
2. For each source, fetch its files and run its extractor:
   `sh tests/corpora/<extractor> WORK FILE...`, with an empty scratch
   directory and the cached files in `sources.txt` order. The extractor
   prints one record per pattern on stdout:
   `MODIFIERS<TAB>HINTS<TAB>PATTERN`. MODIFIERS are pcre2test modifiers.
   HINTS are `-`, or a comma-separated list of `http` (add the HTTP
   subjects) and `lower` (lowercase the subjects).
3. `generate.awk` drops and caps as above. pcre2test then compiles each
   kept pattern alone, and `classify.awk` matches its output back to the
   patterns. A line pcre2test refuses (`** ...`), such as an unknown
   modifier, fails the run.
4. `generate.awk` writes the compiling patterns with their subjects to
   `testinput-<source>`, and the refused ones to
   `testinput-<source>-errors`.

`--check` first runs three negative self-tests: a source with the wrong
SHA-256 fails and keeps no file; an extractor that emits a modifier
pcre2test refuses fails the run; the check fails on a file with such a
line. It then runs pcre2test over every written file. The check fails on
a `** ` line, on a run that stops early, on a `testinput-<source>`
pattern that does not compile, and on a `-errors` pattern that does.

## Adding a source

1. Pin it: add lines to `sources.txt` with an immutable URL (a release
   asset, or a commit in the URL), its SHA-256 (`sha256sum`) and its
   licence. Within a source, URL basenames must differ, because the cache
   file is `<source>--<basename>`. Check that the licence allows a public
   CI corpus; if it does not, gate it the way Suricata is gated.
2. Write the extractor: `<name>.sh` (unpack, pick files in a fixed order)
   and usually `<name>.awk` (POSIX awk, run in the C locale under busybox
   in the dev container). Map the consumer's compile options and flag
   syntax to pcre2test modifiers, and cite where the consumer sets them.
3. Run `sh ci/corpora.sh --check` twice and `cmp` the output, run
   shellcheck on the new script, and add the source to the table above.

## Run time

The run is single-threaded. On the arm64 GCE builder (c4a-standard-32),
with a warm cache:

- `sh ci/corpora.sh --check` takes 39 s. A cold cache adds about 12 s for
  the downloads (about 45 MB, almost all of it the rebar tarball).
- `sh ci/corpora.sh --with-suricata --check` takes 2 min 45 s. Most of
  that is pcre2test matching the 4 KiB subjects against the ET Open
  patterns.
- Without `--check`, writing the files takes about 10 s (about 15 s with
  Suricata).
