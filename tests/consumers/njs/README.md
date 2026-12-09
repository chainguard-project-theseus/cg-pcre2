# njs

njs, nginx's JavaScript engine, built standalone against Wolfi's
`pcre2-dev`, with its RegExp tests run on cg-pcre2's `libpcre2-8.so.0`.
njs implements JavaScript `RegExp` on PCRE2: it translates JS syntax to
PCRE2's, compiles with `PCRE2_ALT_BSUX` and `PCRE2_MATCH_UNSET_BACKREF`
and sets `pcre2_set_compile_extra_options` (11 imports).

Mode: the consumer's own test suites (not a differential).

## Versions

- njs **1.0.2** (git tag `1.0.2`, commit `72e6a980b9bf`, from
  `codeload.github.com`), the version of Wolfi's `njs-1.0.2`.
- test262 at commit `045bf6f9966c`, the one njs pins in
  `test/njs_test262.version` (`run.sh` checks they agree).

Both are pinned by SHA-256 in `run.sh`. Bump them together with Wolfi's
`njs`.

## What runs

`./configure --no-openssl --no-libxml2 --no-zlib --no-quickjs` (the
optional modules and the QuickJS engine do not touch RegExp; configure
must find PCRE2), then `make njs build/njs_unit_test build/njs_test262`,
and the harness's `loaded` check on all three binaries. Then two suites,
each first on the system libpcre2-8 (the baseline, printed) and then with
`LD_LIBRARY_PATH=$CG_PCRE2_LIB`:

- **`njs_unit_test`**, in full: 6107 cases. Its `-f` filter selects whole
  suites, not cases, and the RegExp and
  `String.prototype.{match,replace,split,search}` cases sit in its main
  `script` suite with the rest, so the whole binary runs (in seconds). A
  failing case's id is `unit:HASH`, the first 12 hex digits of the
  SHA-256 of the script it printed; `unit:mismatch` if the parsed
  failures do not add up to its count, `unit:exit` if it stopped early.
- **test262 through njs's own runner** (`njs_test262` with
  `test/njs_test262.conf`, `--isolation=process`) on
  `built-ins/RegExp`, `annexB/built-ins/RegExp` and
  `built-ins/String/prototype/{match,matchAll,replace,replaceAll,search,split}`:
  1149 variants, of which njs's config skips 135 (features njs lacks).
  This is what njs's `test/` directory holds for RegExp: its `test/js`
  scripts use no regexes. The 104 cases njs's
  `test/njs_test262.failures` lists fail upstream (ES features njs does
  not implement) and are ignored, like TAP TODOs; they fail the same way
  on both libraries. Any other failing case's id is `test262:PATH`.

## Left out

- The nginx modules (`ngx_http_js_module`, `ngx_stream_js_module`): they
  run the same engine, and building them needs nginx's source tree.
- `make shell_test` (needs `expect`) and `lib_test` (no regexes).
- The QuickJS engine, whose RegExp is QuickJS's own, not PCRE2.

## Expected failures

None: both suites pass on cg-pcre2 as on the system libpcre2-8.

## Packages

None beyond the check's environment (`build-base`, `pcre2-dev`).

## Time

`make consumers NAME=njs` takes about 25 seconds on either
GCE builder (arm64 27 s, amd64 22 s) with the cg-pcre2 build and the
downloads cached; the njs build is most of it, each suite run takes a
second or two. Far inside the check's 50 minutes.
