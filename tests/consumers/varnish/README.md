# varnish

varnish built from source against Wolfi's `pcre2-dev`, with its regex
varnishtest cases run on cg-pcre2's `libpcre2-8.so.0`. varnish compiles
every `~` and `!~` of a VCL, and every `regsub` and `regsuball`, when it
loads the VCL. It compiles ban expressions (`ban req.url ~ ...`, VCL
`ban()`, `std.ban()`) when the ban is added. It sets `match_limit` and
`depth_limit` from its `pcre2_match_limit` and `pcre2_depth_limit`
parameters, calls `pcre2_jit_compile` unless `pcre2_jit_compilation` is
off, and reads `PCRE2_INFO_SIZE` (14 imports).

## Versions

- varnish **9.1.0**, the release tarball of tag `varnish-9.1.0`
  (`github.com/varnish/varnish/releases/download/varnish-9.1.0/varnish-9.1.0.tar.gz`,
  2026-09-21, with `configure` and the `vtest2` submodule included). It is the
  version of Wolfi's `varnish-9.1.0-r3`, which builds the same tag from git.
  It is pinned by SHA-256 in `run.sh`. Bump it with Wolfi's `varnish`.
- Wolfi's one patch, `0001-tls-constify.patch` (upstream `1e1c99347ff`),
  applied by `run.sh` with `sed`. OpenSSL 4.0 returns `const X509_NAME`
  pointers, which the build's `-Werror` refuses otherwise.

## What runs

`./configure --with-sphinx-build=true` keeps PCRE2 JIT on (its default,
and `run.sh` checks `USE_PCRE2_JIT` in `config.h`). Sphinx builds only
the HTML documentation, which `make` never runs, so a stand-in saves
installing it. Then `make`, and the harness's `loaded` check on `varnishd
-C`, which compiles a VCL with a regex.

The 91 tests below then run, each in its own in-tree `varnishtest -i
-t 120` (the binaries of this build tree), `nproc` at a time. They run
twice: first on Wolfi's libpcre2-8, whose failures are printed as the
baseline (none today), then with `LD_LIBRARY_PATH=$CG_PCRE2_LIB`, whose
failures go to the harness. The library path reaches varnishd, its VCL
compiler and varnishtest's own `expect ~` and `logexpect` matching. Each
test gets its own varnishtest because a varnishtest aborts when its
cleaner cannot remove the directory of a varnishd that died, and one
shared run would then lose every result.

The tests (`bin/vinyltest/tests/<id>.vtc`):

```
b00015 b00028 b00033 b00050 b00068 b00093 c00001 c00005 c00006 c00018
c00019 c00021 c00042 c00047 c00067 c00069 c00070 c00071 c00084 c00087
c00093 c00103 c00105 c00107 c00141 c00143 c00145 e00003 e00026 e00028
e00033 e00035 e00036 f00001 g00005 g00007 i00002 l00000 l00001 m00023
m00053 o00001 o00002 o02001 r00251 r00409 r00466 r00502 r00769 r00896
r00913 r00917 r00921 r00984 r01030 r01109 r01312 r01504 r01557 r01566
r01576 r01644 r02923 r03079 r03706 r03865 r03962 r04245 r04336 r04369
s00003 s00012 t02016 t02022 t02027 u00002 u00006 u00014 v00004 v00009
v00011 v00016 v00017 v00018 v00020 v00021 v00039 v00051 v00060 v00065
v00068
```

They were picked from the 936 tests with this awk, which takes a test
when a line outside vtest's own `expect` lines uses `~`, or when a line
uses `regsub`, `regsuball`, a `pcre2_*` parameter or the debug VMOD's
regex helpers:

```sh
awk 'FNR == 1 { if (hit) print prev; hit = 0; prev = FILENAME }
  /regsub|regsuball|pcre2_|vre_limit|just_return_regex/ { hit = 1 }
  /~/ && !/^[ \t]*(expect|#)/ && !/^[ \t]*vtest / { hit = 1 }
  END { if (hit) print prev }' bin/vinyltest/tests/*.vtc
```

That gives 95 tests, and 4 are left out (below). The `~` rule also takes
a few ACL matches (`client.ip ~ acl`), which run no regex, and VSL
queries (`varnishlog -q`, `logexpect -q`), which do. The vre limit tests
are `r01576` (a backtracking-heavy pattern that must hit the match or
depth limit) and `r01644` (`pcre2_match_limit` set to 100 and 200 on the
CLI).

Test ids: the test name (`c00006`), `NAME:skip` for a test that skipped,
or `NAME:WANT>GOT:HDRS` for a test that failed an `expect`: the value the
test wants (libpcre2's answer) and the one it got, from varnishtest's
`EXPECT ... failed` line, each as its `cksum` CRC unless it is a short
plain word, then the CRC of the headers of the response that `expect` read
(Date left out; r01576's `found`), so `expected-failures.txt` pins both
answers. A test that timed out or saw varnishd die keeps its bare name.
Each test's output (its whole log when it failed) is in
`target/consumers/varnish/{system-libpcre2,cg-pcre2}/NAME.log`.

## Left out

- `h00006` and `h00007`: they need an `haproxy` binary (`feature cmd`),
  and their `~` is an ACL match.
- `p00005` and `p00008`: they need the deprecated persistent storage,
  which this build does not have (`vcache_builtwith persistent_storage`).
- The other varnishtest cases (out of scope), and the VMOD tests under
  `vmod/tests`.
- A second pass with `pcre2_jit_compilation` off: varnishtest has no
  global switch for it, and cg-pcre2's JIT path is the interpreter anyway
  (ABI-008).

## Expected failures

`expected-failures.txt` lists 1 test. The 17 regex-ban tests pass:
varnish's bytewise copy of a `pcre2_code` (`VRE_export`: `PCRE2_INFO_SIZE`
bytes, `memcpy`, then `pcre2_code_free` of the original) now works
(ABI-017).

- **`r01576:500>200:2654987990`, documented deviations.** `^/(A{1,2}B)+$` is regular, so
  cg-pcre2 runs it on the linear-time engine (ABI-013), where varnish's
  match and depth limits do not trip (ABI-004). The 16 KiB URL matches
  instead of failing with a limit `VCL_Error` and a 500. `r01644`, which
  sets `pcre2_match_limit` on a backtracking path, passes.

## Packages

`pkgconf`, `python-3.13` (varnish's code generators),
`py3.13-docutils-bin` (`rst2man` and `rst2html`, which configure
requires), `libedit-dev`, `ncurses-dev` and `openssl-dev`: the parts of
Wolfi's build environment that the build needs.

## Time

On the GCE builders (32 vCPUs), with the cg-pcre2 build and the download
cached, `make consumers NAME=varnish` takes about a minute
on arm64 and on amd64, the whole run
included. The configure and build take most of it, and each pass of the
91 tests takes about 15 seconds. That is far inside the check's 50
minutes, so nothing is sharded.
