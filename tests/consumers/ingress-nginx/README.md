# ingress-nginx

A **differential** on the nginx of Wolfi's prebuilt
`ingress-nginx-controller`. The controller generates nginx regexes from
Kubernetes Ingress objects (`use-regex`, `rewrite-target`, wildcard hosts,
CORS origins, blocked user agents and referers) and its nginx imports 22
libpcre2-8 functions, among them `pcre2_dfa_match` and
`pcre2_set_match_limit` through its lua-nginx-module.

Mode: differential. ingress-nginx has no regex test suite of its own that
runs without Kubernetes; its e2e tests need a cluster.

## Versions

Wolfi's `ingress-nginx-controller-1.15` (1.15.10-r11), installed through
`packages`: its `/usr/bin/nginx` is nginx 1.27.1 with lua-nginx-module
0.10.29, built with `--with-pcre-jit` against Wolfi's libpcre2-8. The
binary is used as Wolfi ships it: building it means the controller's
`build.sh`, a dozen third-party modules and a Go toolchain, and the
package's YAML pins all of that already.

## What runs

`run.sh` starts `/usr/bin/nginx` on `nginx.conf` (the fixed
configuration; `run.sh` adds `conf/run.conf` with `user root;` as root
and the `pcre_jit` setting) and sends the 154 requests in `requests` with
curl, recording each response's status and body. Every response carries
the captures of the regexes that matched in its body. The configuration
has 50 regex `location`s, 7 rewrites, 2 wildcard `server_name`s, 2 `if`
regexes and 4 `map`s with regex keys, in the forms the controller's
template generates:

- `location ~* "^PATH"` for each path of a `use-regex` or
  `rewrite-target` server (`buildLocation`), with captures, named
  captures, lookahead, lazy and bounded repeats, alternation and inline
  options;
- `rewrite "(?i)PATH" TARGET break;` and `proxy_pass` for
  `rewrite-target` (`buildProxyPass`), to a second server that echoes the
  rewritten URI;
- `server_name "~^(?<subdomain>[\w-]+)\.DOMAIN$"` for a wildcard host
  (`buildServerName`);
- `if ($http_origin ~* ((ORIGIN)|(ORIGIN))$ )` for `cors-allow-origin`,
  `map` blocks for `skip-access-log-urls`, `block-user-agents` and
  `block-referers`, and `if ($ssl_client_s_dn !~ ...)` for
  `auth-tls-match-cn` (on a request header here, without TLS).

The requests run once on the system libpcre2-8 (the reference, which
must answer every request) and once with `LD_LIBRARY_PATH=$CG_PCRE2_LIB`.
Each request whose status or body differs is a failing id: the request's
id from `requests`. The whole differential runs twice: as the controller
runs nginx (`pcre_jit` off, its default), and with `pcre_jit on;` (ids
prefixed `jit/`), where nginx calls `pcre2_jit_compile` for every regex.
`start` (`jit/start`) is nginx failing to start on cg-pcre2, a regex it could
not compile. The responses are in
`target/consumers/ingress-nginx/{system,cg-pcre2,jit/system,jit/cg-pcre2}/results`.

## Left out

- The controller's Lua code (balancer, certificate handling, canary by
  header pattern), which needs the controller running against a cluster.
  Its `ngx.re` calls are what `tests/consumers/openresty` tests.
- ModSecurity (`modsecurity` links libpcre2-8 itself) and the CRS rules:
  a consumer of its own.
- `ingress-nginx-controller-1.14`: the same nginx and modules.

## Expected failures

None: every response is the same on both libraries, with and without
`pcre_jit`.

## Packages

`ingress-nginx-controller-1.15`, which pulls in its runtime dependencies
(lua-resty-core, LuaJIT, ModSecurity, ...).

## Time

`make consumers NAME=ingress-nginx` takes 30 to 50 seconds
on the GCE builders (arm64 50 s, amd64 32 s), most of it installing the
package; the four runs of the requests take a few seconds.
