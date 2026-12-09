# postfix

postfix's `pcre:` lookup tables (`src/util/dict_pcre.c`, Wolfi's
`postfix-pcre`) on cg-pcre2's `libpcre2-8.so.0`: postfix's own `dict_pcre`
unit tests, and a differential of `postmap -q` over a fixture table.

- **Version.** postfix 3.11.7, the release Wolfi's `postfix-3.11.7` is
  built from (`postfix.yaml` at `wolfi-dev/os` main, 2026-10-23): the
  `v3.11.7` tag of `github.com/vdukhovni/postfix`, commit `2324a9e9`.
  `run.sh` fetches that commit's tarball from codeload.github.com, pinned
  by SHA-256.
- **Build.** `make makefiles` with Wolfi's PCRE2 settings
  (`CCARGS=-DHAS_PCRE=2 $(pcre2-config --cflags)`, `-std=gnu17`,
  `AUXLIBS_PCRE` from `pcre2-config --libs8`), then `make`. Two
  differences from Wolfi's build, neither in the regex path: Wolfi builds
  the maps as `dlopen()`ed plugins (`dynamicmaps=yes shared=yes`), which
  need an installed `dynamicmaps.cf`, so here `dict_pcre.c` is linked in;
  and with no Berkeley DB (`-DNO_DB`, as Wolfi) the default table types
  are `texthash` instead of Wolfi's `lmdb`, as nothing here needs an
  indexed table.
- **Proof.** `loaded` on `postmap -q` of a key in the fixture table.
- **What runs.**
  - `util:TEST`: postfix's `dict_pcre` tests in `src/util` (`make
    dict_pcre_tests`: `dict_pcre_test`, `miss_endif_pcre_test`,
    `dict_pcre_file_test`, `dict_inline_pcre_test`), each of which runs
    `dict_open` on a `pcre:` table and compares its output with the
    test's `.ref`, with `SHLIB_ENV=LD_LIBRARY_PATH=...` (postfix's own
    hook for the library path). They run on the system libpcre2-8 first,
    whose failures are printed as the baseline (none), then on cg-pcre2's.
    The `.ref` files expect the tables to belong to an unprivileged user,
    so as root `run.sh` gives them to uid 65534.
  - `postmap:ID`: a differential. Each of the 27 keys of `keys.txt` is
    looked up in `table.pcre` with `postmap -q`, once per library, and a
    key whose output, warnings or exit status differ fails, as
    `postmap:ID:SYSTEM>CG-PCRE2` (each output's `cksum` CRC, the work
    directory written as `WORK`), so `expected-failures.txt` pins the
    pair. The table
    covers `if`/`endif` blocks and `if !/re/`, `!/re/`, the `i`, `x`, `A`
    and `U` flags (postfix's patterns are caseless by default), `$1`,
    `${1}` and `$(1)` substitutions with unset groups and `$$`,
    backreferences, lookbehind, POSIX classes, raw UTF-8 bytes, and three
    patterns pcre2_compile refuses (postmap's warning carries the error
    text and offset).
  - A few known answers of the system run (`check` in `run.sh`) guard
    against a broken table or `main.cf`, which would fail the same way on
    both libraries.
- **Left out.** postfix's other tests (`dict_regexp` is POSIX `regcomp`,
  not libpcre2) and the MTA itself: `smtpd` restrictions, `header_checks`
  and `body_checks` look tables up through the same `dict_pcre.c`. postfix
  calls only eight libpcre2-8 functions, all on this path.
- **Time.** `run.sh` takes about 12 seconds on the arm64 GCE builder (32
  vCPUs, source cached) and 18 with 8 CPUs, the check's `large`; `make
  remote TARGET=consumers NAME=postfix` takes 24 seconds in all on both
  the arm64 and the amd64 builder. The check's `postfix` instance (arm64,
  `large`) takes 48 to 77 seconds, building cg-pcre2 included.

## Expected failures

One documented deviation: `postmap:catastrophic`. `/^(a+)+$/` is regular,
so cg-pcre2 runs it on its linear-time engine and answers "no match" for 29
`a`s and a `b`, where libpcre2 backtracks into its default match limit
and postmap warns `match limit exceeded`; the lookup result is the same
(ABI-013).

## Packages

`m4` (postconf's build generates its parameter tables with it). `main.cf`
names the users `mail` and `nobody` and the group `nogroup`, which Wolfi's
base layout has.
