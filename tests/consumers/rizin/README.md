# rizin

Wolfi's prebuilt rizin on cg-pcre2's `libpcre2-8.so.0`, `libpcre2-16.so.0`
and `libpcre2-32.so.0` at once. rizin is the only Wolfi package that links
all three widths: `librz_util` (`librz/util/regex.c`) calls each width's
functions by name (`pcre2_compile_8`, `_16`, `_32`, ...): compile, match,
the JIT compile and stack functions, `pattern_info`,
`code_copy_with_tables`, `set_newline` (`PCRE2_NEWLINE_NUL`),
`get_error_message` and `config(UNICODE)`, with `UTF|UCP|
MATCH_INVALID_UTF|NO_UTF_CHECK`, `LITERAL`, `EXTENDED_MORE` and partial
matching. The 16- and 32-bit ones serve `/z` regex string search over
UTF-16 and UTF-32 text in binary data; the 8-bit ones `/z` over 8-bit
text, `~` grep and some 30 other call sites.

- **Mode:** the upstream tests, on Wolfi's prebuilt binaries.
- **Version:** rizin 0.9.1, Wolfi's `rizin` package (0.9.1-r1), whose
  `rizin.yaml` checks out tag `v0.9.1` (commit `c3a90e92`). `run.sh`
  fails unless `rizin -v` reports 0.9.1 and that commit, so the test db
  always matches the binaries; a Wolfi bump fails here until the pins
  move. The source is GitHub's tag archive of `rizinorg/rizin`
  (`codeload.github.com`), pinned by SHA-256. The binaries the db opens
  come from `rizinorg/rizin-testbins` at `7f54b497`, the last commit
  before the v0.9.1 tag (rizin's CI checks out the testbins' master),
  a 224 MB codeload archive pinned by SHA-256, extracted as `test/bins`.
- **Checks:** `librz_util.so` has `NEEDED` `libpcre2-8.so.0`, `-16` and
  `-32`, and imports `pcre2_compile_{8,16,32}`, `pcre2_match_{8,16,32}`,
  `pcre2_code_copy_with_tables_8` and `pcre2_set_newline_8`.
- **Phase 1, rz-test:** the package's `rz-test` (`-L -o results.json`)
  on four db files of the pinned source: `db/cmd/regexp` (6 tests),
  `db/cmd/cmd_search_z` (84: `/z` with regexes over ASCII, UTF-8,
  UTF-16 LE/BE, UTF-32 LE/BE, EBCDIC and IBM code pages, the NUL
  newline), `db/cmd/cmd_search` (57) and `db/cmd/feat_grep` (29, the
  `~` grep). Each runs on the system libraries (the baseline, printed)
  and then with `LD_LIBRARY_PATH=$CG_PCRE2_LIB`. A test rz-test reports
  `failed` on cg-pcre2 is a failing id `db/<db>:<name>` (the test's `NAME`
  with every character outside `[A-Za-z0-9._-]` made `_`). `BROKEN=1`
  tests (2 in `cmd_search`, 1 in `feat_grep`) are upstream's known
  failures: counted as `broken`, not failures, and a `fixed` one is
  printed.
- **Phase 2, unit tests:** `test/unit/test_regex.c` (11 functions) and
  `test/unit/test_str_search.c` (16) of the pinned source, compiled with
  `cc` against Wolfi's `rizin-dev` headers and libraries (`pkg-config
  rz_core rz_search rz_util`, as `test/unit/meson.build` links every
  rizin library), instead of a meson build of all of rizin: the tests
  are the same, and they run against the shipped `librz_util` rather
  than a rebuild of it. A function without minunit's `<function> OK`
  (or `IGN`) line failed, or its binary died before it: failing id
  `unit/test_<name>:<function>`. Baseline first, then cg-pcre2.
- **Proof:** `loaded --lib libpcre2-8.so.0 --lib libpcre2-16.so.0 --lib
  libpcre2-32.so.0` on `rizin -qc 'w abcd; /z "b.*d" r'` (whose output
  must be the hit at 0x1), on `rz-test` over `db/cmd/regexp` (every
  rizin process it starts loads only cg-pcre2's libraries) and on each unit
  test binary.
- **Calls:** loading proves nothing about the wide paths, since the
  `NEEDED` entries load all three libraries in every process. `count.c`,
  an `LD_PRELOAD` shim built by `run.sh` and preloaded into every run
  (rz-test's rizin processes inherit it), counts the calls of
  `pcre2_compile_{8,16,32}` and `pcre2_match_{8,16,32}` and appends one
  line per process to `$RZ_PCRE2_COUNTS`. Two probes run `/z "b.*d" r`
  over `abcd` in UTF-16 LE and UTF-32 LE on cg-pcre2: each must report the
  hit (`bcd` at the second code unit) and have called that width's
  compile and match. Phase 1 on cg-pcre2 must call all six (80 16-bit and
  121 32-bit matches at v0.9.1, from `cmd_search_z` and `cmd_search`);
  each run's sums are printed, baseline included.
- **Totals:** each db file's and unit test's number of tests is pinned
  in `run.sh` (6, 84, 57, 29; 11 and 16 `mu_run_test` lines). A results
  file with another number, on either library, fails the run, so an
  empty or cut-short run cannot read as all passing.
- **Left out:** the rest of the rz-test db (asm, analysis, formats: no
  regex) and the rest of the unit tests.
- **Time:** about 2 minutes for `make consumers NAME=rizin` on an
  8 vCPU machine, cg-pcre2's build and the 224 MB testbins download
  included; phase 1 takes about 10 s, phase 2 a few seconds. The check's
  instance is `medium` with 20 minutes, like the other prebuilt-binary
  consumers.
- **Packages:** `rizin`, `rizin-dev`, `libpcre2-16-0` and `libpcre2-32-0`
  (the baseline), `jq` (rz-test's JSON results), `pkgconf` and
  `binutils` (`readelf`).

`expected-failures.txt` is empty: every test passes on cg-pcre2, as on the
system libraries.
