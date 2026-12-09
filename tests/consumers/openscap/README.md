# openscap

OpenSCAP's PCRE2 use on cg-pcre2's `libpcre2-8.so.0`. OpenSCAP wraps
libpcre2-8 in `src/common/oscap_pcre.c` (10 imports, with
`pcre2_set_depth_limit`). The OVAL `textfilecontent54` probe matches each
`<pattern>` with it, under the depth limit OpenSCAP sets.

- **Mode:** the upstream test suite.
- **Version:** OpenSCAP 1.4.6, the release Wolfi's `openscap` package
  (1.4.6-r0) builds: the GitHub release tarball, pinned by SHA-256 in
  `run.sh`.
- **Build:** CMake, Release, with Wolfi's `-DWITH_PCRE2=True` and gcrypt
  against Wolfi's `pcre2-dev` (`run.sh` checks for `-- Using PCRE2`), the
  tests on, and the optional parts the probe tests do not need (Perl and
  Python bindings, docs, `oscap-docker`) off. `libopenscap.so` must have
  `NEEDED libpcre2-8.so.0`. The tests read results with XML::XPath's
  `xpath`, which Wolfi does not package, so `run.sh` fetches the pure-Perl
  CPAN release (1.48, pinned by SHA-256, over Wolfi's `perl-xml-parser`)
  and adds a wrapper to the tests' `PATH`.
- **Tests:** `tests/probes/textfilecontent54` through `ctest` (8 scripts:
  the probe on files and instances, multiline behaviour, non-UTF-8 files,
  offline mode, symlinks, negative instances, OVAL version validation, and
  the depth limit). They run on Wolfi's libpcre2-8 first, whose failures
  are printed as the baseline (none today), then with
  `LD_LIBRARY_PATH=$CG_PCRE2_LIB` (the build tree's `run` wrapper keeps
  it). A failing id is the script's name without `.sh`, with `:skip` when
  it skipped, or `NAME:WANT>GOT` when the script asserts its definitions'
  results: the results it wants (libpcre2's answer) and the ones oscap
  prints when `run.sh` runs the failed test again on cg-pcre2 with its own
  `TMPDIR`, which keeps the test's output files. Only an assertion failure
  is paired: ctest's `***Failed` with an exit value from 1 to 127 (`ctest
  -T Test` records it), in the suite's run and in the rerun; a script
  whose oscap died of a signal exits 128 and up and keeps the bare name.
  Fewer than 5 tests run is a harness error, not a pass.
- **Proof:** `loaded` on `oscap --version` through the build tree's `run`
  wrapper.
- **Left out:** the rest of the suite. The test runs only the
  `textfilecontent54` probe, whose tests are the ones built around OVAL
  patterns; the other probes' tests mostly need a live system to scan.
- **Time:** the check's `openscap` instance (`large`) takes 42 s, building
  cg-pcre2 and OpenSCAP included. Far inside its 50 minutes, so the CI
  instance runs everything and needs no subset.
- **Packages:** OpenSCAP's required build dependencies, as in Wolfi's
  build (`cmake`, `libxml2-dev`, `libxslt-dev`, `xmlsec-dev`,
  `xmlsec-openssl`, `openssl-dev`, `libgcrypt-dev`, `curl-dev`), and for
  the tests `libxml2-utils` (`xmllint`), `perl` and `perl-xml-parser`
  (XML::XPath), `bash`, `diffutils` and `binutils` (`readelf`).

`expected-failures.txt`: one documented deviation.
`test_recursion_limit:error>true` matches `(?:[^.]|\.\s)*` between audit-rule literals over a long rules
file and wants libpcre2's depth-limit error (-21) in the OVAL result;
the pattern is regular, so cg-pcre2 runs it on the linear-time engine, where
the depth limit does not apply, and the match completes: the definition
is `true` where the test wants `error` (ABI-013).
