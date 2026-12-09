# lighttpd

lighttpd built from source against Wolfi's `pcre2-dev`, with its own tests
and a differential of its regex paths run on cg-pcre2's `libpcre2-8.so.0`.
lighttpd compiles each `=~` and `!~` conditional (`$HTTP["url"]`,
`["host"]`, `["querystring"]`, `$REQUEST_HEADER[...]`) and each
`url.rewrite*` and `url.redirect` key with `PCRE2_UTF` at configuration
time. It calls `pcre2_jit_compile` unless `server.feature-flags` turns
`server.pcre_jit` off. It shares one 10-pair match data among its
conditionals and substitutes `$n` (the rule's captures) and `%n` (the
enclosing condition's) itself (10 imports, and the only user of
`PCRE2_JIT_TEST_ALLOC`).

## Versions

- lighttpd **1.4.85**
  (`download.lighttpd.net/lighttpd/releases-1.4.x/lighttpd-1.4.85.tar.gz`,
  its SHA-256 the one in upstream's `lighttpd-1.4.85.sha256sum`), the
  version of Wolfi's `lighttpd-1.4.85-r4`. It is pinned in `run.sh`. Bump
  it with Wolfi's `lighttpd`.

## What runs

Two modes: the test suite, and a differential, because the suite alone
barely touches the regex paths.

`meson setup -Dwith_pcre2=true` (the build must report `Run-time
dependency libpcre2-8 found: YES`; Wolfi's autotools build uses the
same `--with-pcre2`), then `meson compile`, and the harness's `loaded`
check on `lighttpd -v`.

1. **The test suite**: `meson test`, its 9 tests, run twice, first on
   Wolfi's libpcre2-8 (the baseline, printed, none failing today), then
   with `LD_LIBRARY_PATH=$CG_PCRE2_LIB`. Test ids are meson's names.
   - `test_configfile`: the configuration parser's unit tests.
   - `test_common`: among others `test_keyvalue`, the `$n` and `%n`
     substitution engine behind `mod_rewrite` and `mod_redirect` (the
     former `tests/mod-rewrite.t` and `tests/mod-redirect.t` moved here).
   - `test_mod`: the unit tests of the other built-in modules.
   - the `tests/` suite (`prepare`, `request.t`, `core-condition.t`,
     `mod-fastcgi.t`, `mod-scgi.t`, `cleanup`): a real lighttpd on
     `tests/lighttpd.conf` and `condition.conf`, with `url.redirect`
     rules inside nested conditionals and `$HTTP["host"] =~` and
     `$HTTP["cookie"] =~` blocks.
2. **The differential**: lighttpd on `differential.conf` answers each of
   the 58 requests in `differential.txt`, once on the system libpcre2-8
   and once on cg-pcre2, with `server.pcre_jit` enabled and then disabled.
   Each answer is the status, the `Location`, the `X-*` headers that
   conditionals set and the start of the body, and any difference is a
   failing id, `diff/ID` or `nojit/diff/ID`. The requests cover
   `url.redirect` (captures, `(?i)`, alternation, lookahead and
   lookbehind, lazy quantifiers, back-references, named groups, optional
   groups, atomic groups, POSIX classes, counted repeats, `\Q...\E`, the
   query string), `url.rewrite-once`, `-if-not-file` and `-repeat`, and
   `=~` and `!~` conditionals: nested, `else`, `%n` captures, 9 captures,
   `\p{Lu}` on a percent-decoded UTF-8 path, invalid UTF-8,
   `url.access-deny`, the host, the query string and a request header.
   `run.sh` fails if the system library's answers hold no redirect, so
   a configuration that stopped matching cannot pass quietly. The
   answers are in `target/consumers/lighttpd/diff/{,nojit/}{system,cg-pcre2}.out`.

## Left out

- The autotools build: meson is the build the issue names, and it builds
  the same `--with-pcre2` code.
- The optional modules that need other libraries (`mod_magnet` with Lua,
  the auth backends, TLS): none of them has a regex path of its own.

## Expected failures

None: the suite passes and the differential shows no difference.

## Packages

`meson` and `samurai` (the build), `pkgconf` (meson finds libpcre2-8
with it) and `perl` (the `tests/` suite).

## Time

On the GCE builders (32 vCPUs), with the cg-pcre2 build and the download
cached, `make consumers NAME=lighttpd` takes about 20
seconds on arm64 and on amd64, the whole run
included. The build takes most of it, the suite about a second per pass
and the differential a few seconds. That is far inside the check's 50
minutes, so nothing is sharded.
