# ugrep

ugrep's `-P` (Perl regex) mode on cg-pcre2's `libpcre2-8.so.0`. ugrep
imports 18 libpcre2-8 functions, among them `pcre2_jit_match`, the JIT
stack calls and `pcre2_code_copy_with_tables`, which gives each search
thread its own copy of the compiled pattern.

- **Mode:** the upstream test suite.
- **Version:** ugrep 7.8.5, the tag Wolfi's `ugrep` package (7.8.5-r0)
  builds: GitHub's `v7.8.5` tag archive (`codeload.github.com`), pinned by
  SHA-256 in `run.sh`.
- **Build:** `./configure` (which finds Wolfi's `pcre2-dev`; `run.sh`
  checks `HAVE_PCRE2` in `config.h`) with the compression libraries
  Wolfi's build uses, so the archive checks run too; `src/ugrep` must
  have `NEEDED libpcre2-8.so.0`.
- **Tests:** `tests/verify.sh`, as ugrep's `make test` runs it: once with
  `-J1` (one thread) and once multi-threaded, where the pattern is copied
  per thread. Its four `-P` checks (`-P -iwco -f lorem` on UTF-8, UTF-16,
  UTF-32 and Latin-1 input: the word list as caseless whole-word
  alternatives, each match printed) reach libpcre2-8; the other checks
  run ugrep's own regex engine and are kept because they cost little and
  show the build is sound. verify.sh stops at its first failure, so
  `run.sh` runs a copy whose `ERR` records the failure and goes on; the
  run must still reach `ALL TESTS PASSED` at the end. Both modes run on
  Wolfi's libpcre2-8 first, whose failures are printed as the baseline
  (none today), then with `LD_LIBRARY_PATH=$CG_PCRE2_LIB`. A failing id is
  `<J1|MT>:<check>`, verify.sh's description of the check made a word
  (its file list dropped).
- **Proof:** `loaded` on `ugrep -P 'HAVE_PCRE2\s' config.h`.
- **Left out:** nothing of the suite.
- **Time:** the check's `ugrep` instance (`large`) takes 58 s, building
  cg-pcre2 and ugrep included. Far inside its 50 minutes, so the CI instance
  runs everything and needs no subset.
- **Packages:** `zlib-dev`, `bzip2-dev`, `xz-dev`, `lz4-dev`, `zstd-dev`,
  `brotli-dev` (as in Wolfi's build), `bash` (verify.sh), `diffutils`
  (`diff -U1`) and `binutils` (`readelf`).

`expected-failures.txt` is empty: every check passes on cg-pcre2.
