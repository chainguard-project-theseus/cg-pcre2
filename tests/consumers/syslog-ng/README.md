# syslog-ng

syslog-ng's regex paths on cg-pcre2's `libpcre2-8.so.0`. syslog-ng imports
11 libpcre2-8 functions, among them `pcre2_jit_compile` and the name-table
queries of `pcre2_pattern_info`, all in its core (`lib/logmatcher.c`):
`match()` and `message()` filters, `subst()` rewrites and
`regexp-parser()`, with `store-matches`, named groups and `global`
substitution.

- **Mode:** a differential. syslog-ng's own unit tests
  (`lib/logmatcher/tests`, `lib/filter/tests`, `lib/rewrite/tests`) need
  criterion, which Wolfi does not package.
- **Version:** syslog-ng 4.12.0, the release Wolfi's `syslog-ng` package
  (4.12.0-r3) is built from: the `syslog-ng-4.12.0.tar.gz` asset of its
  GitHub release, pinned by SHA-256 in `run.sh`.
- **Build:** `./configure` against Wolfi's `pcre2-dev`, `glib-dev`,
  `openssl-4.0-dev`, `ivykis-dev` and `json-c-dev` (system ivykis and
  json-c, as Wolfi builds it), then `make install` into the work
  directory. The optional modules no case loads (amqp, geoip, http,
  redis, sql, stomp, ...; Wolfi builds some) and the unit tests are off;
  the core library, which holds the PCRE2 code, is the same, and
  `libsyslog-ng.so` must have `NEEDED libpcre2-8.so.0`. PCRE2 JIT stays
  on, as in Wolfi's build, so syslog-ng calls `pcre2_jit_compile`.
- **The differential:** each of the 60 cases in `cases.txt` is a log
  path: a `stdin(flags(no-parse))` source reading `messages.txt` (25
  lines: ASCII, Latin, Greek, Cyrillic, CJK, emoji, `key=value` and
  `user@host` pairs, a catastrophic-backtracking subject), the case's
  filters, rewrites or parsers, and a file destination with the case's
  template. Each case runs on the system libpcre2-8 and on cg-pcre2:
  `syslog-ng --syntax-only` on its configuration (its output and exit
  status), then syslog-ng in the foreground with the messages piped in
  (the stdin source ends syslog-ng at the end of its input). The file the
  destination wrote, the output (timestamps removed) and both exit
  statuses must be the same (failing id: the case's). The cases cover
  `match()` with `ignore-case`, `utf8`, `disable-jit`, `store-matches`
  (`$0`..`$9`, named groups, `dupnames`, unset groups) and `not`;
  `message()`; byte-wise against `utf8` dot, class and case folding;
  `subst()` with group references, `global`, empty matches (`''`, `a*`,
  `\b`, lookahead), `icase` and `utf8`; `regexp-parser()` with several
  patterns and a prefix; `if`/`elif`/`else` on `match()`; and 8 invalid
  regexes, whose `pcre2_get_error_message` text syslog-ng prints.
- **Not loggen:** the stdin source puts the messages through the same
  log path as a network source would, and needs no listener, port or
  shutdown signal, so `loggen` is not used.
- **Upstream quirks it shows:** `flags(newline)` ORs
  `PCRE2_NEWLINE_ANYCRLF` (a `pcre2_set_newline` value, 5) into the
  compile options, which sets `PCRE2_ALLOW_EMPTY_CLASS` and
  `PCRE2_AUTO_CALLOUT`; two cases run that path, one of them a pattern
  with an empty class, which only `PCRE2_ALLOW_EMPTY_CLASS` accepts. An invalid pattern in
  `regexp-parser()` crashes syslog-ng 4.12.0 on libpcre2 too, so the
  invalid-regex cases use `match()` and `subst()`.
- **Proof:** `loaded` on `syslog-ng --syntax-only` with a `match()`
  filter, and the log prints `syslog-ng --version` on cg-pcre2.
- **Left out:** the correlation (`radix.c`), multi-line and
  `$(list-search)` regex users, which are modules or template functions
  outside the matcher, and the other matcher types (`string`, `glob`)
  except one `substring` case, which do not reach PCRE2.
- **Time:** 52 s with `make consumers
  NAME=syslog-ng` on arm64 and 50 s on amd64 (GCE builders, 32 vCPUs; the
  whole run, with cg-pcre2's library already built). configure and
  the build take most of it. The check's `large` instance also builds
  cg-pcre2 first, a few minutes, well inside its limit.
- **Packages:** `glib-dev`, `openssl-4.0-dev`, `ivykis-dev`,
  `json-c-dev`, `pkgconf`, `libpcre2-8-0` (the system library) and
  `binutils` (`readelf`).

`expected-failures.txt` is empty: every case gives the same result on
cg-pcre2. The catastrophic `^(a+)+$` case agrees too: syslog-ng treats a
match error as no match.
