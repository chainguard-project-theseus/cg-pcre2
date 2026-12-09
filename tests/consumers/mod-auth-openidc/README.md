# mod-auth-openidc

mod_auth_openidc, the Apache OpenID Connect module, on cg-pcre2's
`libpcre2-8.so.0`. It is one of the two Wolfi families that call
`pcre2_substitute` (with `PCRE2_SUBSTITUTE_GLOBAL` and
`PCRE2_SUBSTITUTE_OVERFLOW_LENGTH`, retrying with the length the overflow
reports), and it reads its first capture with
`pcre2_substring_get_bynumber` and `pcre2_substring_free`. Its
`oidc_util_regexp_substitute` and `oidc_util_regexp_first_match` helpers
(`src/util/pcre_subst.c`) serve `OIDCRemoteUserClaim` and
`OIDCOAuthRemoteUserClaim` with a regex, `Require claim` with `~` values
and `OIDCRedirectURLsAllowed`.

Mode: upstream's own tests (its libcheck unit tests, `make check`), not
a differential: `test/test_util` links the module's code and calls
those helpers directly, so the suite reaches PCRE2.

## Versions

- mod_auth_openidc **2.4.20.4** (the release tarball
  `github.com/OpenIDC/mod_auth_openidc/releases/download/v2.4.20.4/mod_auth_openidc-2.4.20.4.tar.gz`),
  the version of Wolfi's `mod-auth-openidc-2.4.20.4-r0`.
- httpd **2.4.71** (`archive.apache.org`), the version of Wolfi's
  `apache2-2.4.71-r0`, which Wolfi builds the module against.

Both are pinned by SHA-256 in `run.sh`. Bump them with Wolfi's packages.

## What runs

httpd is built and installed into the work directory as in
`tests/consumers/apache2` (`--with-pcre=pcre2-config`, but only the few
default modules): the module needs its `apxs` and headers, and its unit
tests link Apache stubs, not httpd. Then `./configure
--with-apxs=<that apxs>` (configure finds Wolfi's `pcre2-dev` through
pkg-config; `run.sh` checks that `HAVE_LIBPCRE2` is defined and that the
module and `test/test_util` are linked against `libpcre2-8.so.0`) and
`make`, as Wolfi's build does, and the harness's `loaded` check on
`test/test_util`. Everything links with `-Wl,--enable-new-dtags`, so
libtool's rpath of `/usr/lib` does not win over `LD_LIBRARY_PATH`.

`make -C test check` then runs all 17 tests: the 13 libcheck unit-test
programs (`test_util`, `test_jose`, `test_proto`, `test_handle`, ...),
the replay of the fuzz targets' seed corpora (`fuzz/run-fuzzers.sh`) and
three source checks. It runs twice: first on Wolfi's libpcre2-8, whose
failures are printed as the baseline, then with
`LD_LIBRARY_PATH=$CG_PCRE2_LIB` added to the suite's own
`AM_TESTS_ENVIRONMENT` (so it reaches the tests, not make), whose
failures go to the harness. The log lists the result of each regex test
of `test_util` on cg-pcre2: `test_util_expr_substitute` (substitution,
including an output larger than the first buffer, a too-long input and a
bad pattern), `test_util_expr_first_match`, `test_util_expr_parse`,
`test_util_expr_exec` and the two `test_util_pcre_*` tests
(`pcre2_substring_get_bynumber` error arms, a failing compile).

Test ids: `PROGRAM:TEST` for a libcheck test that failed or errored
(`test_util:test_util_expr_substitute`), and `PROGRAM:exit` for a test
that failed without one. Each test's log is in
`target/consumers/mod-auth-openidc/{system-libpcre2,cg-pcre2}/`.

No module or test source is changed (since 2.4.20.4, `test/test_jose.c`
includes the `<openssl/bio.h>` it uses, which `run.sh` used to add).

## Left out

- The module inside a running httpd: its regex paths are the helpers the
  unit tests call, and `tests/consumers/apache2` covers httpd's own
  `ap_regex`.
- Redis, memcache over TLS, jq and Brotli support: optional, off in
  Wolfi's build too (no regex use).

## Expected failures

None: every test passes on both libraries. (Up to 2.4.20.3,
`test_jose:test_jose_legacy_jwt_verify_ec` failed on both with Wolfi's
cjose 0.8; 2.4.20.4 fixed ES256 verification with cjose >= 0.8.0.)

## Packages

`binutils` (readelf), `libapr-dev` and `apr-util-dev` (httpd's APR),
`pkgconf`, `openssl-dev`, `curl-dev`, `jansson-dev` and `cjose-dev` (the
module's dependencies, as in Wolfi's build) and `check-dev` (libcheck,
for the unit tests).

## Time

On the 32-core GCE builders, `make consumers
NAME=mod-auth-openidc` on arm64 takes about 2 minutes 50 seconds and on amd64
about 2 minutes 30 seconds, with the cg-pcre2 build and the downloads
cached. Most of it is the two `make check` runs. Far inside the check's
50 minutes, so nothing is sharded.
