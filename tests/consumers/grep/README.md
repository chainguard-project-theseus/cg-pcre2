# grep

GNU grep's test suite with cg-pcre2's `libpcre2-8.so.0`.

- **Version.** grep 3.12, the release Wolfi's `grep-3.12-r9` is built
  from (`grep.yaml` at `wolfi-dev/os` main, 2026-10-23; Wolfi builds the
  `v3.12` git tag, the release tarball is the same source bootstrapped).
  `run.sh` fetches `grep-3.12.tar.gz` from ftp.gnu.org, pinned by
  SHA-256. Its tar is byte-identical to `grep-3.12.tar.xz`, whose SHA-512
  matches Alpine's `APKBUILD`. The `.gz` avoids needing `xz`.
- **Build.** Wolfi's `./configure --prefix=/usr --datadir=/usr/share`
  against Wolfi's `pcre2-dev`, then `make`; no install, as the tests run
  from the build tree. `run.sh` fails if `config.h` lacks
  `HAVE_LIBPCRE` or `src/grep` lacks `NEEDED libpcre2-8.so.0`.
- **Proof.** `loaded` runs the built `grep -P`, and `grep --version`
  must name cg-pcre2 (`grep -P uses PCRE2 10.49 2026-09-28 (cg)`).
- **What runs.** grep's whole `tests/` suite (`make -C tests check`, in
  parallel) with `LD_LIBRARY_PATH=$CG_PCRE2_LIB`: 128 tests. A test that
  ends `FAIL`, `ERROR` or `XPASS` is a failure, by its name (`pcre-utf8`,
  `filename-lineno`, ...), as `NAME:WANT>GOT` when its log shows the
  answer it wanted (libpcre2's) and the one it got: a Perl test's exit
  statuses, or a shell test's expected and printed lines as `cksum` CRCs
  (`euc-mb` keeps its bare name). The two `XFAIL`s (`glibc-infloop`,
  `triple-backref`) are upstream's own known glibc regex bugs.
- **The PCRE tests must run.** The scripts that run `grep -P`, call
  `require_pcre_` or check `HAVE_LIBPCRE` (20 today: the `pcre-*` tests,
  `version-pcre`, `euc-mb`, `fedora`, `filename-lineno.pl`) must not
  skip; `run.sh` fails if one does. Together they cover what grep imports
  from libpcre2-8: compile and match contexts, `pcre2_maketables` and
  `pcre2_set_character_tables`, `PCRE2_EXTRA_MATCH_WORD` and
  `PCRE2_EXTRA_ASCII_BSD` (`-w`, `(?aD)`), `PCRE2_MATCH_INVALID_UTF`, the
  depth limit grep raises on `PCRE2_ERROR_DEPTHLIMIT` and the JIT stack
  (`pcre-jitstack`), `-z` and `-o`.
- **Prerequisites.** `run.sh` builds the `ja_JP.EUC-JP` locale with
  `localedef` (root) for `euc-mb`. `packages` adds `glibc-locale-en`
  (`en_US.UTF-8`, which the UTF-8 `pcre-*` tests require), GNU `gzip`
  (`pcre-jitstack` runs `gzip -d pcrejit.txt`, which busybox rejects),
  `coreutils` and `perl` as in Wolfi's build, `pkgconf`, `binutils`, and
  `glibc-locales`, `localedef` and `posix-libc-utils-bin` for the locale.
- **Left out, none of them PCRE.** gnulib's own tests (`gnulib-tests/`).
  The seven "expensive" tests (`RUN_EXPENSIVE_TESTS`: `100k-entries`,
  `big-hole`, `big-match`, `long-line-vs-2GiB-read`, `long-pattern-perf`,
  `many-regex-performance`, `mb-non-UTF8-performance`) skip: none runs
  `-P`, and some read gigabyte inputs. Six locale tests skip for want of
  `zh_CN.gb18030`, `cs_CZ.UTF-8`, SJIS, `tr_TR.UTF-8` or `ru_RU.KOI8-R`;
  none runs `-P` either.
- **Baseline.** `make run CMD='env CG_PCRE2_BASELINE=1 sh ci/consumers.sh
  grep'` runs the same tests on the system libpcre2-8 and prints its
  failures (it reports SKIP). With PCRE2 10.49 the only one is `euc-mb`.
  `expected-failures.txt` lists it and two tests of the backtracking
  limit, `pcre-abort` and `filename-lineno.pl`'s `backtracking-with-file`:
  cg-pcre2 runs their regular pattern on its linear-time engine and finds
  the match (ABI-013). cg-pcre2 passes every other test the real library
  passes.
- **Time.** About a minute in the dev container on Apple silicon,
  configure included (build a few seconds, tests about 10 s), well
  inside the check's 50 minutes.
