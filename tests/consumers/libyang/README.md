# libyang

libyang's YANG `pattern` restrictions on cg-pcre2's `libpcre2-8.so.0`.
libyang translates each XML Schema regular expression of a `pattern`
statement into a PCRE2 pattern (`ly_pat_compile_xmlschema` in
`src/ly_common.c`: `\p{Is...}` blocks, `PCRE2_UTF` and
`PCRE2_ENDANCHORED`) and matches string values with it
(`ly_pat_match_xmlschema`): 6 imports.

- **Mode:** the upstream unit tests (cmocka).
- **Version:** libyang 6.4.13, the tag Wolfi's `libyang` package
  (6.4.13-r0) builds: GitHub's `v6.4.13` tag archive
  (`codeload.github.com`), pinned by SHA-256 in `run.sh`.
- **Build:** CMake, Release, shared, as in Wolfi's build, against Wolfi's
  `pcre2-dev`, with `-DENABLE_TESTS=ON` (Wolfi turns them off) and the
  valgrind tests off. `libyang.so` and `utest_pattern` must have `NEEDED
  libpcre2-8.so.0`.
- **Tests:** every `utest_*` (62 today) through `ctest`. Every context
  libyang creates compiles the patterns of its built-in modules
  (`ietf-yang-types`, `ietf-inet-types`: IP addresses, domain names, date
  and time), so each utest reaches libpcre2-8. `utest_pattern`
  (`tests/utests/restriction/test_pattern.c`: patterns, inverted
  patterns, XML Schema blocks and classes) and `utest_string`
  (`types/string.c`) test pattern restrictions directly, and
  `utest_inet_types`, `utest_yang_types` and the data tests validate
  values against the built-in modules' patterns. They run on Wolfi's libpcre2-8 first, whose
  failures are printed as the baseline (none today), then with
  `LD_LIBRARY_PATH=$CG_PCRE2_LIB`. A failed utest is rerun alone to read its
  cmocka output: a failing id is `<utest>:<cmocka test>`, or
  `<utest>:exit` when the binary failed without naming one. Fewer than 50
  tests run is a harness error, not a pass.
- **Proof:** `loaded` on `utest_pattern`.
- **Left out:** the valgrind variants of the same tests, and the `yanglint`
  interactive tests, which add no regex coverage.
- **Time:** the check's `libyang` instance (`large`) takes 45 s, building
  cg-pcre2 and libyang included. Far inside its 50 minutes, so the CI
  instance runs everything and needs no subset.
- **Packages:** `cmake`, `cmocka-dev` and `binutils` (`readelf`).

`expected-failures.txt` is empty: every utest passes on cg-pcre2.
