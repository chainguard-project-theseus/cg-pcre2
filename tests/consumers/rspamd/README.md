# rspamd

rspamd's regex paths on cg-pcre2's `libpcre2-8.so.0`: rspamd's own C++ and
Lua unit tests, and a differential of its match, depth and heap limits.
rspamd wraps libpcre2-8 in `rspamd_regexp` (`src/libutil/regexp.c`), which
its regex rules, `re_cache`, maps, selectors and the Lua API use. It is
the only known family that calls `pcre2_set_heap_limit`.

- **Mode:** the upstream unit tests, plus a differential for the limits.
- **Version:** rspamd 4.2.3, the release Wolfi's `rspamd-4.2.3` is built
  from (`rspamd.yaml` at `wolfi-dev/os` main, 2026-10-23): the `4.2.3` tag
  of `github.com/rspamd/rspamd`, commit `50bde752`. `run.sh` fetches that
  commit's tarball from codeload.github.com, pinned by SHA-256.
- **Build:** cmake and ninja with Wolfi's options (`-DENABLE_PCRE2=ON
  -DENABLE_LUAJIT=ON`, no web UI or examples), against Wolfi's
  `pcre2-dev`, with rspamd's bundled `contrib/` libraries as Wolfi builds
  them. `run.sh` checks that cmake found PCRE2 JIT ("PCRE2 JIT is
  supported" in its output), so
  the JIT paths (`pcre2_jit_compile`, `pcre2_jit_match`, the 1 MiB JIT
  stack) are compiled in. It installs under the scratch directory, where
  the Lua tests and `rspamadm` find rspamd's Lua libraries, and also
  builds the two test programs, `rspamd-test` and `rspamd-test-cxx`.
- **Proof:** `loaded` on `rspamadm lua` of an `rspamd_regexp` match, and
  on `rspamd-test-cxx -tc='*regexp*'`.
- **What runs**, once on the system libpcre2-8 (the baseline, whose
  failures are printed) and once on cg-pcre2's:
  - `cxx:NAME`: every `rspamd-test-cxx` case (872, doctest, read from its
    JUnit report): the `rspamd_regexp` and `re_cache` cases, the
    multipattern and maps cases, and the rest, which reach regexes
    through rspamd's own code. A crash is `cxx:crash`.
  - `lua:CONTEXT/NAME`: every Lua unit test of `test/lua/unit` (1,545)
    (`rspamd-test -p /rspamd/lua`, telescope's `[F]` and `[E]` lines):
    `regxep.lua` (`rspamd_regexp` creation, match, search with captures,
    split, raw and UTF-8 patterns), and the `rspamd_regexp` uses in
    selectors, expressions, `lua_util`, URLs, MIME and tasks. A crash is
    `lua:crash`.
  - `limits:ID`: `limits.lua` through `rspamadm lua`, the differential.
    rspamd sets match 1,000,000, depth 100,000 and heap 64 MiB on every
    match context, assigns a 1 MiB JIT stack, and does not JIT-compile a
    pattern with more than 128 captures. Each case matches one
    `rspamd_regexp` against a subject of a repeated unit, sized below,
    near and above where a limit trips, and prints `true` or `false`
    (rspamd turns a limit error into "no match"). An ID fails when the
    two libraries answer differently.
  - `jit:jitsize`: rspamd logged `cannot exec
    pcre2_pattern_info(PCRE2_INFO_JITSIZE)`, which it does when `JITSIZE`
    is 0 after `pcre2_jit_compile`, and so turned JIT off (now fixed).
- **Why the limits differ.** rspamd's PCRE2 build compiles with options 0
  (`PCRE2_UTF` for a `/u` pattern) and a compile context whose newline is
  `PCRE2_NEWLINE_ANY` (`regexp.c` line 1298). The `NEWLINE_ANYCRLF` it ORs
  into its flags at line 544 is inside `#ifndef WITH_PCRE2`, so it applies
  to PCRE1 builds only. cg-pcre2's linear-time engine now takes a pattern
  under a newline of more than one unit when nothing in it reads the
  newline, so rspamd's regular patterns run there and return the real
  result where libpcre2 returns a limit error (ABI-013). A pattern with a
  backreference runs on the backtracking matcher, whose limits trip at
  cg-pcre2's own counts (ABI-004); where libpcre2 runs JIT code, only the
  1 MiB JIT stack bounds the depth (ABI-008).
- **Left out.** rspamd's functional tests (`test/functional`: Robot
  Framework, a running rspamd, redis and the network) and the
  `rspamd-test` C suites outside `/rspamd/lua`, which do not reach the
  regex wrapper. Hyperscan is off, as in Wolfi.
- **Time:** the check's `rspamd` instance (arm64, `large`, 8 vCPUs)
  takes about 1.5 minutes: building cg-pcre2, building rspamd with ninja, and
  both rounds of the suites. Far inside its 50 minutes, so the CI
  instance runs everything and needs no subset.
- **Packages:** Wolfi's `rspamd.yaml` build environment (`glib-dev`,
  `icu-dev`, `libarchive-dev`, `libsodium-dev`, `luajit-dev`,
  `openssl-dev`, `ragel-dev`, `perl`), plus `cmake` and `samurai`
  (ninja), which its `cmake/*` pipelines bring.

## Expected failures

`expected-failures.txt` lists the nine `limits:` cases whose answers
differ, each with the ABI entries above: seven where libpcre2 stops (JIT
stack, heap or match limit) and cg-pcre2's linear engine answers
(ABI-013), one where libpcre2's JIT stack runs out and cg-pcre2's
backtracking matcher stays under the depth limit (the backreference,
ABI-008, ABI-004), and one just under the match limit, where cg-pcre2
counts one call more (ABI-004). The cases below each limit agree, and so
does `group-backref-60000`, where both stop. No `cxx:` or `lua:` test
fails, on either library: all 872
C++ cases pass, and 1,542 of the 1,545 Lua tests pass with 3 that make no
assertion, the same on both.
