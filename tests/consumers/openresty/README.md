# openresty

OpenResty built from source against Wolfi's `pcre2-dev`, with the `ngx.re`
tests of its bundled lua-nginx-module and lua-resty-core run through
`Test::Nginx` on cg-pcre2's `libpcre2-8.so.0`. `ngx.re.*` is the most
demanding nginx regex surface: the `j` flag (`pcre2_jit_compile`, a JIT
stack), the `d` flag (`pcre2_dfa_match`), `lua_regex_match_limit`
(`pcre2_set_match_limit`), named captures, `gsub` and `split` (22
imports).

Mode: the consumer's own test suites (not a differential).

## Versions

- OpenResty **1.31.8.1** (`openresty.org/download/openresty-1.31.8.1.tar.gz`),
  the version of Wolfi's `openresty-1.31.8.1`. It bundles nginx 1.31.8,
  `ngx_lua-0.10.32rc7` and `lua-resty-core-0.1.35rc2`, with their `t/`
  directories, which are the tests that run.
- `Test::Nginx` 0.32 from CPAN, with the modules it needs that Wolfi does
  not package: `Test::Base` 0.89, `Spiffy` 0.46, `Test::LongString` 0.17,
  `List::MoreUtils` 0.430 (its pure-Perl code) and `Exporter::Tiny`
  1.006003, used in place through `PERL5LIB`.

All are pinned by SHA-256 in `run.sh`. Bump OpenResty with Wolfi's
`openresty`.

## What runs

`./configure --with-pcre-jit --with-debug` into a prefix in the work
directory (configure must report `using system PCRE2 library`), `make`,
`make install`, then the harness's `loaded` check on `nginx -V`. Like
Wolfi's build it uses the system PCRE2 with JIT support on, which nginx
detects from `pcre2_config(PCRE2_CONFIG_JIT)`, so the `j` flag calls
`pcre2_jit_compile`. `--with-debug`, which Wolfi's build does not use, is
for the tests: the `j`-flag tests look for ngx_lua's debug-level
`pcre2 JIT compiled successfully` line.

The test files, in file order (`TEST_NGINX_NO_SHUFFLE=1`), each block
twice (`repeat_each(2)`):

| files | what |
|---|---|
| `ngx_lua/034-match.t` .. `040-gsub-o.t` | `ngx.re.match`, `gmatch`, `sub`, `gsub`, plain and with `o` (compile once, the regex cache), match limits, named captures, bad patterns and their error texts |
| `ngx_lua/047-match-jit.t`, `049-gmatch-jit.t`, `051-sub-jit.t`, `053-gsub-jit.t` | the same with `j` (JIT) |
| `ngx_lua/048-match-dfa.t`, `050-gmatch-dfa.t`, `052-sub-dfa.t`, `054-gsub-dfa.t` | the same with `d` (`pcre2_dfa_match`) |
| `ngx_lua/120-re-find.t` | `ngx.re.find` |
| `lua-resty-core/re-*.t` (8 files) | lua-resty-core's FFI implementation of `ngx.re` (the one OpenResty runs), `ngx.re.split` and `ngx.re.opt` (`jit_stack_size`) |

The issue names `121-re-split.t`; at this version ngx_lua's `121` is
`121-version.t`, and `ngx.re.split` lives in lua-resty-core
(`re-split.t`). The suite runs on the system libpcre2-8 first (the
baseline, printed: no failures) and then with
`LD_LIBRARY_PATH=$CG_PCRE2_LIB`. `OPENRESTY_TESTS` (a list of `DIR/FILE`)
narrows a run.

Test ids: `DIR/FILE:N` for a failing `=== TEST N` block (TAP `# TODO`
failures are upstream's own and are ignored), `DIR/FILE:#N` for a failing
subtest outside a block, `DIR/FILE:exit` for a file that exited non-zero
without either, and `DIR/FILE:skip` for a file that skipped. A failing
block whose every failing subtest printed Test::More's `got:` and
`expected:` is `DIR/FILE:N:WANT>GOT`: the values it expects (libpcre2's
answer) and the ones it got on cg-pcre2, `error: pcre_exec() failed: -N`
as `-N` and any other value as its `cksum` CRC, so `expected-failures.txt`
pins both answers. Each file's TAP output is in
`target/consumers/openresty/{system-libpcre2,cg-pcre2}/DIR/FILE.log`.

## Left out

The rest of ngx_lua's and lua-resty-core's test files: they test
sockets, shared dictionaries, timers and the like, and call regexes only
incidentally. The other bundled modules use nginx core's regex support,
which `tests/consumers/nginx` covers.

## Expected failures

Two, both documented deviations:

- `ngx_lua/047-match-jit.t:7` ("just not hit match limit"): a match limit
  of 2950, just above libpcre2's JIT count for a backreference pattern.
  cg-pcre2 counts its own steps (ABI-004) and runs the interpreter for `j`
  (ABI-008), and trips the limit.
- `lua-resty-core/re-opt.t:1` ("default jit_stack_size too small"): wants
  `PCRE2_ERROR_JIT_STACKLIMIT`; cg-pcre2 has no JIT stack and returns the
  match (ABI-008).

## Packages

`perl` (configure, Test::Nginx), `openssl-dev` and `zlib-dev` (nginx's
ssl and gzip modules, on by default in OpenResty), `linux-headers` (the
bundled LuaJIT), and `perl-uri`, `perl-http-message`, `perl-text-diff`
and `perl-algorithm-diff` (Test::Nginx's dependencies that Wolfi
packages).

## Time

`make consumers NAME=openresty` takes about 3.5 minutes on
either GCE builder (arm64 203 s, amd64 199 s) with the cg-pcre2 build and
the downloads cached: under a minute for the build (`-j32`), the rest for
the two runs of the suite, which start nginx once per block. On the
check's 8-vCPU runner the build takes a few minutes more; inside the 50
minutes, so nothing is sharded.
