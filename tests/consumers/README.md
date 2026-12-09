# tests/consumers

Wolfi consumers of `libpcre2-8`, `libpcre2-16`, `libpcre2-32` and
`libpcre2-posix` built from their upstream sources and tested with
cg-pcre2's libraries in place of the real ones (design 8).
`ci/consumers.sh [name...]` is the runner, `make consumers NAME=<name>`
runs it in the dev container, and the on-request `consumers` check (PR
label `ci/run:consumers`) runs one instance per consumer.

| consumer | what runs |
|---|---|
| `selftest` | Wolfi's prebuilt `grep -P` on a few patterns, and the harness helpers |
| `grep` | GNU grep's tests (its README) |
| `git` | git's PCRE tests (its README) |
| `glib` | GLib's GRegex tests (its README) |
| `nginx` | nginx's regex tests (its README) |
| `php` | php's `ext/pcre` tests (its README) |
| `libselinux` | differential: `file_contexts` lookups, text and `.bin` from each library (its README) |
| `systemd` | differential: Wolfi's prebuilt `journalctl --grep`, and the seven `dlsym` names (its README) |
| `libgit2` | libgit2's clar regex suites (its README) |
| `syslog-ng` | differential: syslog-ng's `match()`, `subst()` and `regexp-parser()` (its README) |
| `openresty` | lua-nginx-module's and lua-resty-core's `ngx.re` tests through Test::Nginx (its README) |
| `ingress-nginx` | a differential on Wolfi's prebuilt ingress-nginx-controller nginx (its README) |
| `njs` | njs's unit tests and its test262 RegExp subset (its README) |
| `haproxy` | haproxy's regex reg-tests under VTest2 (its README) |
| `varnish` | varnish's regex varnishtest cases (its README) |
| `lighttpd` | lighttpd's tests and a rewrite/redirect/conditional differential (its README) |
| `apache2` | httpd's regex tests from the Apache perl framework (its README) |
| `mod-auth-openidc` | mod_auth_openidc's unit tests, its `pcre2_substitute` helpers (its README) |
| `modsecurity` | libmodsecurity's operator and regression tests, and the CRS regression tests through its C API (its README) |
| `suricata` | Suricata's unit tests (`suricata -u`): the `pcre:` keyword, `pcrexform` and every keyword parser (its README) |
| `clamav` | `check_clamav`'s PCRE and regex suites, ctest's `clamscan` tests, and a `clamscan` differential with PCRE subsignatures (its README) |
| `exim` | differential: `exim -be` expansions, `-bh` ACL regexes, Sieve `body` (`pcre2_dfa_match`) and Exim filters (its README) |
| `postfix` | postfix's `dict_pcre` tests, and a differential of `postmap -q` over a `pcre:` table (its README) |
| `rspamd` | rspamd's C++ and Lua unit tests, and a differential of its match, depth and heap limits (its README) |
| `tig` | tig's test suite on `libpcre2-posix.so.3` (`regcomp`, `regexec`, `regerror`, `regfree`) (its README) |
| `zsh` | zsh's `zsh/pcre` module tests, `Test/V07pcre.ztst` (its README) |
| `ugrep` | ugrep's `tests/verify.sh`, single- and multi-threaded (its README) |
| `libyang` | libyang's cmocka utests, XML Schema `pattern` restrictions included (its README) |
| `swig` | swig's regex-rename test-suite cases with Python, and their generated code (its README) |
| `openscap` | OpenSCAP's `textfilecontent54` probe tests (its README) |
| `semgrep` | differential: Wolfi's prebuilt semgrep, `pattern-regex` and `metavariable-regex` rules (its README) |
| `tshark` | differential: Wolfi's prebuilt `tshark`, `-v` and display-filter `matches` over a small capture (its README) |
| `postgis` | address_standardizer's `parse_address` cases, and a differential over `standardize_address` inputs (its README) |
| `r` | R's regex test scripts (`utf8-regex.R`, `PCRE.R`, `reg-tests-2.R`, the `perl = TRUE` parts of `reg-tests-1*.R`), on cg-pcre2 and on the system library, compared (its README) |
| `gdal` | GDAL's autotest REGEXP test, and a differential of SQLite `REGEXP` in the SQLite driver and dialect (its README) |
| `mariadb` | MariaDB's `main.func_regexp_pcre` and `main.func_regexp` through mysql-test-run (its README) |
| `qt` | Qt's `tst_qregularexpression` on `libpcre2-16.so.0`, with Qt's JIT on and off (its README) |
| `fish` | fish's `tests/checks` (`string match -r`, `string replace -r` and the rest) on `libpcre2-32.so.0` (its README) |
| `rizin` | Wolfi's prebuilt `rz-test` on the regex db files (`/z` over UTF-8, -16 and -32 text, `~` grep) and the `test_regex` and `test_str_search` unit tests, on `libpcre2-8`, `-16` and `-32` at once (its README) |

A consumer without a `run.sh` yet prints `SKIP <name>` with its issue.

## What the runner does

1. Installs `curl` if it is missing, then builds cg-pcre2
   (`cargo build --release -p cg-pcre2-capi` and `scripts/link-so.sh`) and
   copies every library it built, `libpcre2-*.so*` (`libpcre2-8` and
   `libpcre2-posix` today, the 16- and 32-bit ones when they land), and
   nothing else into `target/consumers/lib`, the swap directory.
2. Checks that `pcre2_config(PCRE2_CONFIG_VERSION)` from that library
   contains `(cg)`.
3. Per consumer: installs the Wolfi packages its `packages` file lists
   (apk, only the missing ones), runs `run.sh` in an empty
   `target/consumers/<name>/` (its output is also in `log` there), and
   prints `PASS`, `FAIL` or `SKIP <name>`.
4. Prints a summary, `consumers: P passed, F failed, S skipped`, and exits
   1 if any consumer failed.

A consumer passes when `run.sh` exits 0, proved that cg-pcre2 was loaded,
and every test id it reported failing is in its `expected-failures.txt`. A
listed id that passed prints a `NOTICE`: remove its line. A pinned id
fails the consumer instead: a `run.sh` that compares the two libraries'
answers can put both in the id (`ID:SYSTEM>CG-PCRE2`, blanks as `_`, as
rspamd's limits differential does), and a listed id with a `>` that does
not appear means the answers changed (the new pair is then also
unexpected) or a documented difference went away. systemd and postfix pin
their differentials' outputs as `cksum` CRCs, and modsecurity its CRS ids
as the counts of stages that logged the rule only on each library, with a
CRC of those stages. A test that checks libpcre2's answer itself pins the
pair as `ID:WANT>GOT`, read from what the failing test prints: the answer
it wants (libpcre2's) and the one it got on cg-pcre2, as a short token
(`filename-lineno:2>0`) or a `cksum` CRC of the text with run-to-run noise
normalized. glib (a `g_assert_error`'s codes and message), grep (exit
statuses, `compare` diffs), openresty (TAP `got:`/`expected:`), openscap
(definition results), php (`.exp` and `.out`), varnish (a failed `expect`
and its response's headers) and modsecurity's `regression/` ids (the
report's reason and logs) do; each `run.sh` says how. Only an ordinary
assertion failure is paired: a crash, a timeout or a missing result in the
first run, or a failure the extraction does not recognize, keeps an id no
pinned line matches.

## A consumer directory

`tests/consumers/<name>/` (lowercase letters, digits and `-`) holds:

- **`run.sh`**, run with `sh` and this environment:

  | variable | what |
  |---|---|
  | `CG_PCRE2_LIB` | the swap directory, holding only cg-pcre2's `libpcre2-*.so*` |
  | `CG_PCRE2_ROOT` | the repository root |
  | `CG_PCRE2_WORK` | the consumer's empty scratch directory, also the working directory |
  | `CG_PCRE2_FAILURES` | append failing test ids here, one per line |
  | `CG_PCRE2_CACHE` | the download cache, kept across runs (`target/consumers/cache`) |
  | `CG_PCRE2_HARNESS` | `ci/consumers.sh`, for the helpers below |

  It fetches the source release Wolfi ships, pinned by version and
  SHA-256, builds it against Wolfi's `pcre2-dev` headers with PCRE2
  support on, runs the regex-relevant test subset with
  `LD_LIBRARY_PATH=$CG_PCRE2_LIB`, and appends each failing test id to
  `$CG_PCRE2_FAILURES`. Exit status: 0 when the tests ran (whatever they
  found), 77 to skip (print `SKIP <reason>` first), anything else for a
  harness or build error.
- **`expected-failures.txt`**: the test ids that may fail, one per line
  with a `#` reason. Allowed reasons: the test fails with the real
  libpcre2 too (say how you showed it), a documented cg-pcre2 deviation (link
  its `docs/abi-changes.md` entry), or a cg-pcre2 bug (link its issue).
- **`packages`** (optional): the Wolfi packages `run.sh` needs beyond the
  check's environment, one per line, `#` comments allowed.
- **`README.md`**: the upstream version and the Wolfi package version it
  matches, what runs, what is left out and why, and how long it takes.

The helpers:

- `sh "$CG_PCRE2_HARNESS" fetch URL SHA256 [FILE]` downloads `URL` into
  `$CG_PCRE2_CACHE/FILE` (default: the URL's last path segment), verifies
  the SHA-256 and prints the path. A cached file is re-verified, and a
  mismatch fails without keeping the file.
- `sh "$CG_PCRE2_HARNESS" loaded [--lib SONAME]... PROGRAM [ARG...]` runs a
  program under `LD_DEBUG=libs` with `LD_LIBRARY_PATH=$CG_PCRE2_LIB` and
  passes only if the loader initialized each `SONAME` (default
  `libpcre2-8.so.0`) from `$CG_PCRE2_LIB` and from nowhere else. Any file of
  the library counts (`libpcre2-8.so`, its real file name, a `dlopen`),
  in any process the program starts. A consumer of the POSIX wrapper
  names both libraries, `--lib libpcre2-posix.so.3 --lib
  libpcre2-8.so.0`. Every `run.sh` must call it at least once (on the
  built program, or a test binary), or the consumer fails.

## CI limits

Each instance of the check must finish within 50 minutes on a `large`
runner (8 vCPU); shard or pick a subset, and say why in the README. The
check's network egress is a fixed list (crates, the Wolfi apk hosts, and
the upstream tarball hosts of the five consumers). A consumer that needs
another host or package in the check's environment says so in its PR.
