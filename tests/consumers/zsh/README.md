# zsh

zsh's `zsh/pcre` module on cg-pcre2's `libpcre2-8.so.0`. The module
(`Src/Modules/pcre.c`) is the only part of zsh that links libpcre2-8: 9
imports, behind `pcre_compile`, `pcre_study`, `pcre_match`, the
`-pcre-match` condition and `setopt rematch_pcre` (`[[ ... =~ ... ]]`).

- **Mode:** the upstream test suite.
- **Version:** zsh 5.9.2, the tag Wolfi's `zsh` package (5.9.2-r2)
  builds: GitHub's `zsh-5.9.2` tag archive of the zsh-users mirror
  (`codeload.github.com`), pinned by SHA-256 in `run.sh`.
- **Build:** `autoreconf -fi` and Wolfi's configure options
  (`--enable-pcre`, `--enable-multibyte`, `--enable-zsh-secure-free`, ...)
  against Wolfi's `pcre2-dev`; `run.sh` checks that `zsh/pcre` is built
  as a dynamic module and that `pcre.so` has `NEEDED libpcre2-8.so.0`.
  Only `Src/` is built (the docs need yodl, which Wolfi patches out too),
  and the modules are installed into `Test/Modules` as `make check` does.
- **Tests:** `Test/V07pcre.ztst`, all 12 cases: non-ASCII and raw IMETA
  matching, inversion, `pcre_compile` flags (anchored, caseless),
  `pcre_match -b` and `-n`, NUL bytes in the subject and the pattern, the
  `-pcre-match` infix condition, bash compatibility (`BASH_REMATCH`), a
  segfault regression, switching between C and UTF-8 locales, and an
  empty capture. It runs with `ZTST_continue=1` (on past a failing
  case), first on Wolfi's libpcre2-8, whose failures are printed as the
  baseline (none today), then with `LD_LIBRARY_PATH=$CG_PCRE2_LIB`. A
  failing id is `V07pcre:<case>`, the case's description made a word, or
  `V07pcre:file` when the file failed without naming one. A run where the
  module did not load (ztst skips the whole file) or fewer than 10 cases
  ran is a harness error, not a pass.
- **Proof:** `loaded` on `zsh -f -c 'zmodload zsh/pcre; pcre_compile a;
  pcre_match a'`.
- **Left out:** the rest of zsh's tests, which do not load `zsh/pcre`.
- **Time:** the check's `zsh` instance (`large`) takes 1m 8s, building
  cg-pcre2 and zsh included. Far inside its 50 minutes, so the CI instance
  runs everything and needs no subset.
- **Packages:** `autoconf`, `automake`, `ncurses-dev` (as in Wolfi's
  build), `glibc-locale-en` (`en_US.UTF-8` for the multibyte cases) and
  `binutils` (`readelf`).

`expected-failures.txt` is empty: every case passes on cg-pcre2.
