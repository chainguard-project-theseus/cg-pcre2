# tig

tig's test suite with cg-pcre2's POSIX wrapper, `libpcre2-posix.so.3`, and
the `libpcre2-8.so.0` under it. tig is one of the four Wolfi consumers of
the wrapper (frr, mariadb and xterm are the others) and the one with a
test suite that reaches it. Built with PCRE2, tig includes `pcre2posix.h`,
so its `regcomp`, `regexec`, `regerror` and `regfree` calls are
`pcre2_regcomp` and so on: searches (`/`, `?`, find-next, the
`ignore-case` option, which adds `REG_ICASE`), the search highlight, and
`color "/.../"` rules in a tigrc.

- **Version.** tig 2.6.1, the release Wolfi's `tig-2.6.1` is built from
  (`tig.yaml` at `wolfi-dev/os` main, 2026-10-23; Wolfi checks out the
  `tig-2.6.1` tag and runs autoconf). `run.sh` fetches the release's
  `tig-2.6.1.tar.gz` asset from GitHub, which ships `configure`, pinned
  by SHA-256.
- **Build.** Wolfi's `./configure --prefix=/usr --sysconfdir=/etc`
  against Wolfi's `pcre2-dev` and `ncurses-dev`, then `make`; no install,
  as the tests run `src/tig`. `run.sh` fails unless `config.h` has
  `HAVE_PCRE2`, `src/tig` has `NEEDED` on both `libpcre2-posix.so.3` and
  `libpcre2-8.so.0`, and it imports the four `pcre2_reg*` names.
- **Proof.** `loaded --lib libpcre2-posix.so.3 --lib libpcre2-8.so.0`
  on `tig --version`, which must also name cg-pcre2 (`PCRE2 version 10.49
  2026-09-28 (cg)`). A negative check follows: with cg-pcre2's
  `libpcre2-posix.so*` taken out of a copy of the swap directory, the
  loader takes the system's `/usr/lib/libpcre2-posix.so.3`, and `loaded`
  must fail on it.
- **The suite.** tig's whole `make test` (153 tests, 568 assertions) with
  `LD_LIBRARY_PATH=$CG_PCRE2_LIB`, under `script(1)`: tig's harness reads the
  terminal's settings from `/dev/tty`. A test with a `[FAIL]` assertion
  or no result is a failure, by its path under `test/`
  (`main/search-test`, ...). Three tests skip, none for want of PCRE2:
  `diff/diff-highlight-color-test` (needs git's contrib `diff-highlight`),
  `graph/gh-490-heap-buffer-overflow-test` (AddressSanitizer builds only)
  and `main/search-preload-test` (needs a tig built with readline;
  Wolfi's build environment has no `readline-dev`, nor does this one). `count.c`, preloaded, counts the calls into the wrapper:
  the suite makes 24 `regcomp` and 2,389 `regexec` calls (searches,
  highlights and the built-in tigrc's rules) and no `regerror` call; the
  run fails if it makes no `regcomp` or `regexec` call.
- **The differential.** `regex-test`, a tig test with no assertions of
  its own, runs once on the system libraries and once on cg-pcre2's, and
  their outputs must be equal:
  - the 35 searches in `cases.txt` in the main view of tig's `repo-one`
    test repository, each from the top and then find-next, compared by
    tig's `save-view` dump (the selected commit). They cover literals,
    anchors, classes, intervals, groups, a back reference, PCRE syntax
    (`\d`, `\b`, lookaround, lazy and inline `(?i)`), UTF-8 bytes, an
    empty match, `ignore-case` (yes and smart-case), and seven invalid
    patterns. A pattern with `^` is searched through a `bind` in the
    tigrc, since tig's script reads `^X` as a control key. Failing id:
    `regex:<case>`;
  - five tigrc `color "/.../"` rules, three valid ones that type lines of
    the log view (its `save-view` dump), and two invalid ones whose
    warnings on stderr carry regerror's message. Failing id:
    `regex:colors`;
  - every regerror code and message, which `count.c` logs (tig shows
    them only on its status line, which its dumps leave out): 18 of them,
    such as `unbalanced () at offset 7` and `bad escape sequence at
    offset 7`. Failing id: `regex:regerror`.
- **Left out.** The search highlight's position (`draw.c` calls
  `regexec` with `pmatch`): tig's dumps hold text, not attributes, so
  only its calls are counted. The suite's tests that need readline,
  `diff-highlight` or AddressSanitizer, as above.
- **Baseline.** `make run CMD='env CG_PCRE2_BASELINE=1 sh ci/consumers.sh
  tig'` runs the suite on the system libraries and prints its failures
  (it reports SKIP). With PCRE2 10.49 there are none.
- **Time.** About a minute (build a few seconds, the suite 16 to 45 s,
  the differential a few seconds) in a local Wolfi container on Apple
  silicon, with cg-pcre2 already built. The check's instance builds cg-pcre2
  first, a few minutes, well inside its limit.
- **Packages.** `ncurses-dev` and `pkgconf` (the build), `git` (the
  tests' repositories), `script` (a terminal for the harness),
  `glibc-locale-en` (every test sets `en_US.UTF-8`), `binutils`
  (`readelf`), and `libpcre2-posix-3` and `libpcre2-8-0` (the system
  libraries of the baseline, the differential and the negative check).

`expected-failures.txt` is empty: the suite and the differential pass.
