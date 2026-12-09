# nginx

nginx built from source against Wolfi's `pcre2-dev`, with the
regex-relevant tests of the nginx-tests suite run on cg-pcre2's
`libpcre2-8.so.0`. nginx compiles every `location ~`, `server_name ~`,
`map` and `rewrite` regex at configuration time, walks the name table
itself for named captures, and calls `pcre2_jit_compile` with `pcre_jit
on` (15 imports).

## Versions

- nginx **1.31.8** (`nginx.org/download/nginx-1.31.8.tar.gz`), the
  version of Wolfi's `nginx-mainline-1.31.8-r0`.
- nginx-tests at commit `47e78403ba75` (2026-10-21), its last commit
  before nginx's `release-1.31.8` tag, from `codeload.github.com`.

Both are pinned by SHA-256 in `run.sh`. Bump them together with Wolfi's
`nginx-mainline`.

## What runs

`./configure --with-http_ssl_module --with-stream --with-stream_ssl_module
--with-stream_ssl_preread_module` (the modules the tests below need; the
build must report `using system PCRE2 library`), `make`, then the harness's
`loaded` check on `nginx -V`. Then 21 test files, each run twice with
`LD_LIBRARY_PATH=$CG_PCRE2_LIB`:

- as is: `pcre2_compile` and `pcre2_match`;
- with `TEST_NGINX_GLOBALS='pcre_jit on;'` (ids prefixed `jit/`): nginx
  asks `pcre2_config(PCRE2_CONFIG_JIT)`, which says yes, then calls
  `pcre2_jit_compile` on every regex. nginx logs a failure there only at
  info level and goes on, so this pass also writes an info-level error log
  and reports `jit/FILE:jit_compile` if it holds a
  `pcre2_jit_compile() failed` line.

The files:

| files | regexes in |
|---|---|
| `rewrite.t`, `rewrite_if.t`, `rewrite_set.t`, `rewrite_unescape.t` | `rewrite`, `if ($var ~ ...)`, captures `$1`..`$9` |
| `map.t`, `map_complex.t`, `map_volatile.t`, `stream_map.t` | `map` keys, named captures in `stream_map.t` |
| `http_server_name.t`, `stream_server_name.t` | `server_name ~`, named captures, `\Q..\E`, `\p{N}` |
| `http_location.t`, `http_location_auto.t`, `http_location_predicate.t`, `http_location_predicate_extra.t` | `location ~` and `~*`, nested, and among predicate locations |
| `referer.t`, `proxy_redirect.t`, `proxy_cookie.t` | `valid_referers ~`, `proxy_redirect ~`, `proxy_cookie_domain`/`_path ~` |
| `ssi_if.t` | SSI `if expr="$v = /re/"`, named captures |
| `http_error_page.t`, `http_try_files.t`, `upstream_sticky_route.t` | regex locations with captures, `map` named captures |

The issue names `regex*.t` too; nginx-tests has no such file at this
commit. The files above were picked by grepping nginx-tests for regex
syntax in configurations; the rest of the suite (about 500 files) uses
regexes only incidentally or not at all, and tests other modules.

Test ids: `FILE:N` for a failing subtest `N` (TAP `# TODO` failures are
upstream's own and are ignored), `FILE:exit` for a file that exited
non-zero without a failing subtest, and `FILE:skip` for a file that
skipped (a missing module or Perl dependency would otherwise pass
silently). Each file's TAP output is in
`target/consumers/nginx/{plain,jit}/FILE.log`.

As root (the check, the dev container), the test configurations get
`user root;`: nginx's workers would otherwise run as `nobody`, which cannot
enter the tests' 0700 temporary directories.

## Left out

- `h3_server_name.t`: needs an `http_v3` build and Perl's `CryptX` for its
  QUIC client; its regexes are the ones `http_server_name.t` covers.
- `fastcgi_split.t` (`fastcgi_split_path_info`): needs Perl's `FCGI`,
  which Wolfi does not package.

## Expected failures

None: every file passes in both passes.

## Packages

`openssl-dev` and `zlib-dev` (nginx's ssl and gzip modules), `openssl`
(the tool, for test certificates), `perl` and `perl-io-socket-ssl`
(nginx-tests and its TLS client).

## Time

`make consumers NAME=nginx` takes about 25 seconds in the dev container
on Apple silicon with the cg-pcre2 build and the downloads cached; most of it
is the nginx build. Far inside the check's 50 minutes, so nothing is
sharded.
