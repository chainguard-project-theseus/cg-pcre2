# haproxy

haproxy built from source against Wolfi's `pcre2-dev`, with its regex
reg-tests run under VTest2 on cg-pcre2's `libpcre2-8.so.0`. haproxy
compiles every operator-written regex in ACLs (`-m reg`, `*_reg`),
converters (`regsub`, `map_reg`, `map_regm`), header and path rewrites
(`replace-header`, `replace-value`, `replace-path`, `replace-pathq`) and
health-check expectations (`rstring`, `rstatus`) when it parses its
configuration. With `USE_PCRE2_JIT=1` it also calls `pcre2_jit_compile` on
each one and treats any error other than `PCRE2_ERROR_JIT_BADOPTION` as a
fatal configuration error (design 10, ABI-008), and calls
`pcre2_jit_match` when that compile returns 0 (11 imports).

## Versions

- haproxy **3.4.7** (`www.haproxy.org/download/3.4/src/haproxy-3.4.7.tar.gz`,
  its SHA-256 the one upstream publishes), the version of Wolfi's
  `haproxy-3.4-3.4.7-r0`, the only haproxy stream Wolfi still builds.
- VTest2 at commit `da5d692cc035` (2026-09-19, VTest2 2.1 and one fix), the
  commit varnish 9.1.0 pins as its `vtest2` submodule. It comes from the
  GitHub mirror `varnish/VTest2` through `codeload.github.com`.
  `code.vinyl-cache.org`, where haproxy's `scripts/build-vtest.sh` clones
  it, refuses archive downloads (HTTP 403).

Both are pinned by SHA-256 in `run.sh`. Bump haproxy with Wolfi's
`haproxy-3.4`, and VTest2 when haproxy's reg-tests need a newer one.

## What runs

VTest2 is built as `scripts/build-vtest.sh` builds it. haproxy is built
with `make TARGET=linux-glibc USE_THREAD=1 USE_PCRE2=1 USE_PCRE2_JIT=1
USE_OPENSSL=1 USE_GETADDRINFO=1`, which is Wolfi's set without Lua, Prometheus and
namespaces, because no chosen test needs them. `run.sh` checks that
`haproxy -vv` lists `+PCRE2` and `+PCRE2_JIT`, then runs the harness's
`loaded` check on `haproxy -vv`.

The 13 reg-tests below then run under one `vtest -k -j<nproc> -t 30`
with `HAPROXY_ARGS='-dM -dI -dW'` (the defaults of haproxy's
`scripts/run-regtests.sh`). They run twice: first on Wolfi's libpcre2-8,
whose failures are printed as the baseline (none today), then with
`LD_LIBRARY_PATH=$CG_PCRE2_LIB`, whose failures go to the harness. The
library path reaches haproxy and vtest alike, so vtest's own
`expect ... ~ "regex"` lines also run on cg-pcre2.

| test (`reg-tests/`) | regexes in |
|---|---|
| `checks/healthcheck-section` | `tcp-check expect rstring` |
| `checks/http-check` | `http-check expect rstatus` |
| `checks/http-check-expect` | `http-check expect hdr ... -m reg`, `fhdr ... value -m reg` |
| `checks/tcp-check_min-recv` | `tcp-check expect !rstring` |
| `http-rules/converters_ipmask_concat_strcmp_field_word` | `map_regm` |
| `http-rules/del_header` | `del-header ... -m reg` (request and response) |
| `http-rules/map_redirect` | `regsub(:\d+$,,)` in a redirect and an ACL |
| `http-rules/map_regm_in_acl` | `map_regm` inside an ACL over an iterating fetch |
| `http-rules/map_regm_with_backref` | `map_regm` with `\1` back-references, `replace-value` |
| `http-rules/path_and_pathq` | `replace-path`, `replace-pathq` with captures |
| `http-rules/replace_header_host_authority` | `replace-header host (.*) \1\1\1\1\1` |
| `http-rules/replace_header_limits` | `replace-value (.*) \1\1`, repeated past the buffer limit |
| `sample_fetches/vars` | `regsub` in `set-var-fmt` and on the CLI |

The tests were picked with this grep over the 307 `.vtc` files:

```sh
grep -rlE -e '(-m reg|_reg[^a-z_]|_regm|regsub|regm\(|rstring|rstatus|rbinary|rheader|replace-(header|value|path|pathq|uri)|expect +[!]?r[a-z]+ )' \
  --include='*.vtc' reg-tests
```

It finds 14 files. The 14th, `log/log_cbor.vtc`, matches only in a
comment. No 3.4.7 reg-test uses `http-request replace-uri`.

Test ids: the test's path under `reg-tests/` without `.vtc`
(`http-rules/path_and_pathq`), or `PATH:skip` for a test vtest skipped.
The vtest output of each pass is in
`target/consumers/haproxy/{system-libpcre2,cg-pcre2}.log`, with the full log
of each failing test, which `run.sh` also prints. vtest's `-q` is not
used: it drops those logs.

## Left out

- The other reg-tests (out of scope): they compile no regex in haproxy,
  though many use vtest's `expect ~`.
- haproxy's Lua, QUIC and Prometheus options: none of the chosen tests
  needs them.

## Expected failures

None: all 13 tests pass on both libraries.

`http-rules/map_regm_with_backref` used to fail now and then on cg-pcre2
alone, with `FATAL: exception not rethrown` and signal 6 in vtest. At the
end of a test vtest cancels its syslog thread (`pthread_cancel`), which
may then be inside `pcre2_compile` or `pcre2_match` for its `expect ~`.
cg-pcre2 reached a cancellation point there: the `open` in
`std::thread::available_parallelism`, which regex-automata called the
first time the linear engine built a regex in the process. So the
cancellation unwind started inside cg-pcre2, hit the entry point's
`catch_unwind`, and glibc aborted vtest. Entry points now make no such
call (design 5.3 rule 9, `tests/abi/cancel.c`). Under `vtest -j32` the
test failed 8 times in 600 runs on cg-pcre2 before the fix, 0 times in 900
runs after it, and never on libpcre2.

## Packages

`openssl-dev` (haproxy's `USE_OPENSSL` and VTest2), `zlib-dev` (VTest2),
`linux-headers` (haproxy's Linux target) and `python-3.13` (VTest2
generates its HPACK table with `python3`).

## Time

On the GCE builders (32 vCPUs), with the cg-pcre2 build and the downloads
cached, `make consumers NAME=haproxy` takes about 25
seconds on arm64 and on amd64, the whole run
included. The builds take most of it, and each pass of the 13 tests takes
a few seconds. That is far inside the check's 50 minutes, so nothing is
sharded.
