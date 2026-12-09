# libgit2

libgit2's regex tests on cg-pcre2's `libpcre2-8.so.0`. libgit2 imports 7
libpcre2-8 functions behind its `git_regexp_*` wrapper
(`src/util/regexp.c`), which config multivars and globs, diff drivers
(funcname and word regexes) and `revparse`'s `:/<regex>` commit search
use.

- **Mode:** the upstream test suite (clar).
- **Version:** libgit2 1.9.7, the release Wolfi's `libgit2` package
  (1.9.7-r5) is built from: GitHub's `v1.9.7` tag archive
  (`codeload.github.com`), pinned by SHA-256 in `run.sh`.
- **Build:** cmake with Wolfi's options, `-DREGEX_BACKEND=pcre2` (checked
  in the generated `git2_features.h`) and the system zlib, against
  Wolfi's `pcre2-dev`. Differences, none in the regex path: the tests are
  on (Wolfi sets `BUILD_TESTS=OFF`), and HTTPS, SSH and the CLI are off.
  Only the two test programs, `util_tests` and `libgit2_tests`, are built.
- **Tests:** the clar suites that reach `git_regexp_*`, in TAP form:
  `regexp` (`tests/util/regexp.c`: compile, match, captures, caseless,
  locale independence), `config::multivar` (get, replace and delete by
  value regex), `config::read` (foreach and iterator globs),
  `diff::userdiff` (compiles every built-in funcname pattern),
  `diff::drivers` and `refs::revparse`: 13 and 102 tests. They run twice:
  first on Wolfi's libpcre2-8, whose failures are printed as the baseline
  (none today), then with `LD_LIBRARY_PATH=$CG_PCRE2_LIB`, whose failures
  (`<suite>::<test>`, or the program's name when it stops early) go to
  the harness.
- **Proof:** `loaded` on `util_tests -sregexp`, and both programs must
  have `NEEDED libpcre2-8.so.0`.
- **Left out:** the rest of the suite, which does not reach the regex
  wrapper, and the online tests.
- **Time:** 21 s with `make consumers
  NAME=libgit2` on arm64 and 19 s on amd64 (GCE builders, 32 vCPUs; the
  whole run, with cg-pcre2's library already built). The build
  takes most of it, each run of the suites a few seconds. The check's
  `large` instance also builds cg-pcre2 first, a few minutes, well inside its
  limit.
- **Packages:** `cmake`, `python3` (clar's test generator), `zlib-dev`,
  `pkgconf`, `binutils` (`readelf`).

`expected-failures.txt` is empty: every test passes on cg-pcre2.
