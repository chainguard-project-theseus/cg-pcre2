# clamav

ClamAV's PCRE logical-signature tests on cg-pcre2's `libpcre2-8.so.0`,
plus a differential of `clamscan` with PCRE subsignatures written for this
repository. libclamav compiles each PCRE subsignature with `pcre2_compile`
and runs it with `pcre2_match` under `pcre2_set_match_limit` and
`pcre2_set_recursion_limit` (100000 and 2000 by default), without JIT (16
imports).

- **Version.** ClamAV 1.5.2, the release of Wolfi's `clamav-1.5-1.5.2-r7`
  (the 1.5 stream): `clamav-1.5.2.tar.gz` from the GitHub release, pinned
  by SHA-256 in `run.sh`. Wolfi ships ClamAV prebuilt (no YAML on
  `wolfi-dev/os` main), but its packages have no test programs, so
  `run.sh` builds it.
- **Build.** CMake with `-DENABLE_TESTS=ON` against Wolfi's `pcre2-dev`.
  Milter, clamonacc, man pages and doxygen are off. Two workarounds, both
  outside the PCRE path:
  - **OpenSSL 3.** The vendored `openssl-sys` 0.9.109 refuses OpenSSL 4,
    Wolfi's default `openssl-dev`, so `packages` installs
    `openssl-3.6-dev`. Wolfi's ClamAV links `libssl.so.3` too.
  - **curl headers.** The applications need libcurl's headers, but
    Wolfi's `curl-dev` depends on `openssl-4.0-dev`, which conflicts with
    `openssl-3.6-dev`. So `run.sh` takes `include/curl` from curl
    8.23.0's release tarball (Wolfi's curl version, pinned by SHA-256) and
    links the system's `libcurl.so.4`.
- **Proof.** `loaded` on the built `clamscan --version`, and libclamav
  must have `NEEDED libpcre2-8.so.0`. ctest bakes the configure-time
  `LD_LIBRARY_PATH` into its tests' environment, so `run.sh` configures
  with a directory of its own there (`pcre2lib`). That directory is empty
  for the baseline run and holds a link to cg-pcre2's library for the second
  run. Before each run, `LD_DEBUG=libs` checks that `clamscan` loads the
  intended library.
- **What runs.** Each part runs twice: on the system libpcre2-8 (the
  baseline, printed in the log), then on cg-pcre2.
  - `check_clamav` with `CK_RUN_SUITE=matchers` (8 checks, including
    `test_pcre_scanbuff` and `test_pcre_scanbuff_allscan`, which parse
    and run PCRE logical subsignatures) and `CK_RUN_SUITE=regex` (212
    checks: `cli_regex2suffix`, `regex_list`, the phishing scanner, and
    `cli_regcomp`). Ids are `check_clamav/TEST:ITERATION`.
  - ctest's `clamscan` test: pytest over `unit_tests/clamscan`, 105
    cases. They include `regex_test.py`, with LDB PCRE rules (`/` and `:`
    inside the regex) and YARA regex strings, plus the allmatch, offset
    and container-signature tests. Ids are `clamscan/FILE::TEST`.
  - The differential. `pcre.ldb` holds 23 logical signatures, each a hex
    trigger plus a PCRE subsignature. Between them they cover the PCRE
    flags (`i`, `s`, `m`, `x`, `g` with a match count, `A`, `e` with an
    offset), backreferences, lookaround, named groups, atomic and
    possessive groups, recursion, conditionals and binary escapes.
    `fixtures.txt` describes 37 files, positive and negative. `clamscan
    --allmatch -d pcre.ldb` scans them all. On the system library, each
    result must be the one `fixtures.txt` gives, or `run.sh` stops: that
    check keeps the script honest. Each file whose result differs on
    cg-pcre2 is a failing id `diff/NAME`. One signature, `(a+)+$` on 34
    `a`s, trips libpcre2's match limit (`-47`, logged at `--debug`). On
    cg-pcre2 it ends in no match on the linear engine (ABI-013). Both
    verdicts are clean.
- **Left out.** The other ctest tests (`libclamav` runs all of
  `check_clamav`, plus `clamd`, `freshclam`, `sigtool` and the Rust
  tests), which do not exercise PCRE beyond the parts above. Also left
  out: `clamd` and `clamdscan`, which scan through the same libclamav.
- **Time.** 2m10s for the consumers check's `large` instance, cg-pcre2's
  build included. Most of it is the build: C plus the Rust crates the
  tarball vendors. The tests take about 20 seconds a run. CI runs
  everything, and so do the GCE builders (`make consumers NAME=clamav`).
- **Packages.** `cmake`, `openssl-3.6-dev`, `zlib-dev`, `bzip2-dev`,
  `libxml2-dev`, `json-c-dev`, `ncurses-dev` (clamdtop), `check-dev`
  (`check_clamav`), `py3-pytest` (ctest's feature tests), and `binutils`
  (`readelf`).

`expected-failures.txt`: none. Every test passes on cg-pcre2, and the
differential has no differences.
