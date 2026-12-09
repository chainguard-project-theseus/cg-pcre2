# apache2

Apache httpd's `ap_regex` on cg-pcre2's `libpcre2-8.so.0`. Every regex in
an httpd configuration or request goes through `ap_regcomp`, `ap_regexec`
and `ap_regsub` (`server/util_pcre.c`): `RewriteRule` and `RewriteCond`,
`SetEnvIf` and `BrowserMatch`, `<If>` and `ap_expr` `=~`,
`<LocationMatch>`, `<DirectoryMatch>`, `AliasMatch`, `RedirectMatch`,
`Header ... expr=`, SSI `<!--#if expr -->` and `Substitute`. httpd imports
8 libpcre2-8 functions, none of them JIT.

Mode: upstream's own tests (the Apache perl test framework), not a
differential.

## Versions

- httpd **2.4.71** (`archive.apache.org/dist/httpd/httpd-2.4.71.tar.gz`),
  the version of Wolfi's `apache2-2.4.71-r0`.
- httpd-tests (the perl framework) at commit `2879045700cf` (2026-11-05),
  its last commit before the 2.4.71 release, with its `Apache-Test`
  submodule at `ed33bc9265f4` (`perl-apache-test`), both from
  `codeload.github.com`.

All three are pinned by SHA-256 in `run.sh`. Bump httpd with Wolfi's
`apache2`, and the framework to its last commit before that release.

## What runs

`./configure --with-pcre=$(command -v pcre2-config)
--enable-mods-shared=all --enable-load-all-modules --with-mpm=prefork`
(Wolfi's `pcre2-dev`, as Wolfi's build uses; `run.sh` checks that httpd
is linked against `libpcre2-8.so.0`), `make`, `make install` into the
work directory, then the harness's `loaded` check on `httpd -v`, which
then prints `Server loaded: ... PCRE 10.49 2026-09-28 (cg)`.
`--enable-load-all-modules` puts every module's `LoadModule` line in the
installed `httpd.conf`, which Apache::Test inherits; httpd's own CI runs
the framework the same way. Three modules are left out of the build:
LDAP (Wolfi's `libldap` is static only and cannot link into a module),
`mod_ssl` (no regex tests here, and the framework's TLS setup needs more
Perl) and `mod_session_crypto` (Wolfi's apr-util OpenSSL driver does not
load with OpenSSL 4).

The build links httpd with `-Wl,--enable-new-dtags`: libtool gives it an
rpath of `/usr/lib`, which as a `DT_RPATH` would win over
`LD_LIBRARY_PATH`; as a `DT_RUNPATH` it does not.

`perl Makefile.PL -apxs` and `t/TEST -configure` set the framework up.
Then the server starts (`t/TEST -start-httpd`), the files below run one
by one (`t/TEST -run-tests -verbose FILE`) and the server stops. This
happens twice: first on Wolfi's libpcre2-8, whose failures are printed as
the baseline (none today), then with `LD_LIBRARY_PATH=$CG_PCRE2_LIB` on the
server, whose failures go to the harness. Each pass reads the running
server's `/proc/PID/maps` and fails unless it mapped the library that
pass is for. The framework and its clients run on the system library.

| file | regexes in |
|---|---|
| `t/modules/rewrite.t` (89) | `RewriteRule`, `RewriteCond`, backreferences, `[B]`/`[NE]` escaping, maps |
| `t/modules/setenvif.t` (143) | `SetEnvIf`, `SetEnvIfNoCase`, `BrowserMatch`, regex attribute names, `$1` |
| `t/apache/expr.t` (229) | `Require expr` (`.htaccess`) with `=~`, `!~`, `$0`..`$9`, `split s/re/.../` |
| `t/apache/expr_string.t` (29) | `ap_expr` string expressions through `LogMessage`, `split/, /` |
| `t/modules/alias.t` (134) | `AliasMatch`, `RedirectMatch`, `ScriptAliasMatch`, `<LocationMatch>` with named groups (`MATCH_NUMBER`) |
| `t/modules/authz_core.t` (504) | `<LocationMatch>` sections and their merging |
| `t/modules/directorymatch.t` (2) | `<DirectoryMatch ^>` |
| `t/modules/include.t` (100) | SSI `<!--#if expr="$x = /re/" -->` |
| `t/modules/headers.t` (380) | `Header ... expr=`, `Header edit` (regex replace) |
| `t/modules/substitute.t` (19) | `Substitute s/re/.../` through `ap_regsub` |

Test ids: `FILE:N` for a failing subtest `N` (TAP `# TODO` failures are
upstream's own and are ignored), `FILE:exit` for a file that did not
print an `ok` for each test it planned, and `FILE:skip` for a file that
skipped (a missing module or Perl dependency would otherwise pass
silently). Each file's TAP output is in
`target/consumers/apache2/{system-libpcre2,cg-pcre2}/`.

The framework refuses to run as root (httpd's children would too). As
root (the check, the dev container), `run.sh` runs every framework step
as `nobody`, through `perl` (no `su` or `setpriv` needed).

## Left out

- `t/modules/sed.t` (`mod_sed`, which also uses `ap_regex`): it needs
  Perl's `LWP::Protocol::AnyEvent::http`, which Wolfi does not package.
- `t/modules/proxy.t` (`ProxyPassMatch`): its regexes are the
  `AliasMatch` kind `alias.t` covers, and it needs a backend setup.
- The rest of the suite: non-regex httpd tests (out of scope).

## Expected failures

None: every file passes on both libraries.

## Packages

`binutils` (readelf), `libapr-dev` and `apr-util-dev` (httpd's APR),
`perl` (the framework), `perl-libwww` (LWP, its HTTP client) and
`perl-datetime` (`include.t`).

## Time

On the 32-core GCE builders, `make consumers
NAME=apache2` on arm64 takes about 1 minute 45 seconds with the cg-pcre2 build and
the downloads cached, and on amd64 about 2 minutes 40 seconds with
the downloads and the cg-pcre2 build included. Configure and the httpd
build take most of it; each pass of the ten files takes about 15
seconds. Far inside the check's 50 minutes, so nothing is sharded.
