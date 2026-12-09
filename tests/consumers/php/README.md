# php

PHP's `preg_*` functions (`ext/pcre`) on cg-pcre2's `libpcre2-8.so.0`. PHP
imports 27 libpcre2-8 functions, among them `pcre2_jit_match` and the JIT
stack, `pcre2_get_mark`, `pcre2_maketables` and the match and depth
limits.

- **Version:** PHP 8.5.12, the release Wolfi's `php-8.5` package
  (8.5.12-r0, the newest of Wolfi's `php-8.x` streams) is built from:
  `https://www.php.net/distributions/php-8.5.12.tar.gz`, pinned by
  SHA-256 in `run.sh`.
- **Build:** `./configure --disable-all --enable-cli --with-external-pcre`
  plus `filter`, `pcntl` and `zend_test`, the extensions some tests need.
  Like Wolfi's build it uses Wolfi's `pcre2-dev` (`--with-external-pcre`)
  and keeps PCRE JIT support on, which configure detects from
  `pcre2_config(PCRE2_CONFIG_JIT)`; `run.sh` checks it did. So php calls
  `pcre2_jit_compile` and `pcre2_jit_match`, as Wolfi's php does.
- **Tests:** all of `ext/pcre/tests` (174 tests) with `run-tests.php`, the
  default `pcre.jit=1`. `run-tests.php` itself runs on the system
  libpcre2-8; only the php under test gets cg-pcre2's, through a wrapper
  that sets `LD_LIBRARY_PATH=$CG_PCRE2_LIB`. The suite runs twice: first
  on Wolfi's libpcre2-8, whose failures are printed as the baseline (none
  today), then on cg-pcre2's, whose failures go to the harness. The log
  shows the start of each failing test's diff. A failing test's id is
  `ID:EXP>OUT`, the `cksum` CRCs of its `.exp` (the EXPECT section,
  libpcre2's answer) and of its `.out` (what php printed on cg-pcre2), so
  `expected-failures.txt` pins both answers; a test with no `.exp` or
  `.out` (BORKED) is its bare id. `errors01` discards its `preg_split()`
  result and prints only a Boolean, so its OUT also covers what that call
  answers on cg-pcre2 (the `.phpt`'s ini, JIT on): `var_export` of the
  split, `preg_last_error()` and `preg_last_error_msg()`.
- **Proof:** `loaded` on the built `php -r 'preg_match(...)'`, and php
  prints `PCRE_VERSION`, which names cg-pcre2.
- **Left out:** the other SAPIs and extensions, and the `preg_*` tests of
  other extensions (SPL's `RegexIterator`, ...), which run the same
  functions. Two tests skip on both libraries: `bug72463_2` is for
  Windows and `bug70345_old` for PCRE2 before 10.38. `packages` adds the
  de_DE and pt_PT locales so that `ctype_back_to_c` and `locales` run
  (php's `pcre2_maketables` path).
- **Time:** about two minutes on an 8-core arm64 machine: fetch, configure
  and build take most of it, each suite run a few seconds.

`expected-failures.txt`: eight documented deviations. php's limit tests
use regular patterns, which cg-pcre2 runs on its linear-time engine
(ABI-013), so they get the real result instead of the limit error; two
of them also want the JIT stack limit (ABI-008). `bug74183` wants
libpcre2's error 120 for a pattern too large for its link size, which
cg-pcre2 does not have (ABI-007). Remove a line when the harness prints its `NOTICE`.
