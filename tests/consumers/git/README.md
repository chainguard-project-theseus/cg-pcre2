# git

git's `grep -P` and `log -P` tests with cg-pcre2's `libpcre2-8.so.0`.

- **Version.** git 2.56.0, the release Wolfi's `git-2.56.0-r3` is built
  from (`git.yaml` at `wolfi-dev/os` main, 2026-10-23). `run.sh` fetches
  `git-2.56.0.tar.xz` from kernel.org, pinned by SHA-256 (the value in
  kernel.org's signed `sha256sums.asc`). Wolfi also cherry-picks one curl
  credentials fix, which no test here touches.
- **Build.** Wolfi's `config.mak` (`USE_LIBPCRE2`, `NO_REGEX`, ...)
  against Wolfi's `pcre2-dev`, with three differences, none of them in
  the PCRE code path:
  - gettext stays on: the `GETTEXT` test prerequisite needs it, and
    `GETTEXT_LOCALE` gates most of `t7812`. Wolfi sets `NO_GETTEXT`.
  - curl, expat, openssl, python and the Rust subsystems are off, as no
    test here needs them.
  - `make all` only, no install: the tests run from the build tree.
- **Proof.** `loaded` runs the built `git grep -P` and the
  `bin-wrappers/git` the tests use, and the build must have
  `NEEDED libpcre2-8.so.0`.
- **What runs.** With `LD_LIBRARY_PATH=$CG_PCRE2_LIB`, under bash:
  - `t7810-grep`: `-P` patterns, options, `grep.patternType=perl`, and
    `pcre2_jit_match` through cg-pcre2's JIT emulation;
  - `t7811-grep-open`;
  - `t7812-grep-icase-non-ascii`: UTF-8 caseless matching and
    `PCRE2_MATCH_INVALID_UTF` on invalid UTF-8, in `is_IS.UTF-8`;
  - `t7813-grep-icase-iso`: caseless matching with `pcre2_maketables`
    tables in `is_IS.ISO-8859-1`;
  - `t4202-log`: `log -P --grep` and `--author`.
- **Prerequisites.** `run.sh` builds both Icelandic locales with
  `localedef` (root) so `GETTEXT_LOCALE` and `GETTEXT_ISO_LOCALE` hold.
  It fails, rather than passing quietly, if any test was skipped for want
  of `PCRE`, `LIBPCRE2`, `PCRE2_MATCH_INVALID_UTF`, `GETTEXT`,
  `GETTEXT_LOCALE`, `GETTEXT_ISO_LOCALE` or `PERL`. The remaining skips
  are unrelated to PCRE: GPG signing, a TTY, `MB_REGEX` and
  `REGEX_LOCALE` (git's compat regex, not PCRE), and the `!PCRE`
  tests.
- **Test ids.** `<script>.<number>` for a failing test, `<script>` when
  a script dies or does not finish. Upstream's own known breakages
  (`test_expect_failure`) are not counted.
- **Left out.** `t7814`, `t7816` and `t4210` have a few PCRE cases too;
  the scope is the five above.
- **Baseline.** `make run CMD='CG_PCRE2_BASELINE=1 sh ci/consumers.sh git'`
  runs the same tests on the system libpcre2-8 and prints its failures
  (it reports SKIP). With PCRE2 10.49 there are none, so every line of
  `expected-failures.txt` is a cg-pcre2 issue.
- **Time.** About a minute in the dev container on Apple silicon (build
  about 20 s, tests about 10 s), well inside the check's 50 minutes.
- **Packages.** `zlib-dev`, `perl`, `gettext`, `glibc-locales`,
  `localedef`, `posix-libc-utils-bin` (`locale -a`), `xz` and `bash`.
