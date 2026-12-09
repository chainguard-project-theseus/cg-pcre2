# fish

fish's test suite on cg-pcre2's `libpcre2-32.so.0`. fish does all its
regex work in UTF-32, through its fork of rust-pcre2 (`pcre2` with the
`utf32` feature): `string match -r`, `string replace -r` (with
`pcre2_substitute`), `abbr --regex`, `argparse` validation, and the many
shipped functions and completions that call them. It also calls
`pcre2_get_error_message_8`.

- **Mode:** the upstream test suite (littlecheck, `tests/test_driver.py`).
- **Version:** fish 4.9.3, the tag Wolfi's `fish` package (4.9.3-r3)
  builds: GitHub's `4.9.3` tag archive (`codeload.github.com`), pinned by
  SHA-256 in `run.sh`.
- **Build:** `cargo build --locked --release` with fish's default features
  (Wolfi's CMake build runs the same cargo build), against Wolfi's
  `pcre2-dev`. pcre2-sys links the system libraries when pkg-config finds
  them; `PCRE2_SYS_STATIC=0` keeps it from preferring its bundled PCRE2.
  `FISH_BUILD_DOCS=0` skips the man pages (sphinx), which no check needs.
  The Rust crates come from crates.io, and three git dependencies (the
  rust-pcre2 fork and fluent-rs from github.com, fluent-ftl-tools from
  codeberg.org, hence that host in the check's egress), as `Cargo.lock`
  pins them.
- **Not bundled:** `run.sh` fails unless `ldd fish` resolves
  `libpcre2-32.so.0`, `readelf -d` lists it as `NEEDED`, fish defines no
  `pcre2_*_32` function itself and pcre2-sys built no `libpcre2-*.a`.
- **Tests:** every `tests/checks/*.fish` (210 files), `string.fish`,
  `string-advanced.fish` and `regex-import.fish` among them, and every
  other check that uses `string match -r`, `string replace -r` or
  `--regex`. They run twice: first on Wolfi's libpcre2-32, whose failures
  are printed as the baseline (none today), then with
  `LD_LIBRARY_PATH=$CG_PCRE2_LIB`, whose failing checks (`checks/<name>.fish`)
  go to the harness. 163 checks run and 47 skip themselves: the 37 `tmux-*`
  checks, and those that need `sphinx-build`, `man`, Cygwin, a non-English
  locale or `vermin`. The test driver runs in a session of its own
  (`setsid`): in the check's guest the step's process group lies outside
  its PID namespace, `getpgrp()` returns 0, and fish's job control breaks
  (`wait.fish` panics, `cmdsub-limit.fish` hangs) on either library. As
  root (the check, say), the suite runs as uid 65534 with `USER=nobody`, because the checks of permission
  errors (`cd`, `path filter --perm`, `ulimit`, the unreadable config and
  cwd checks, `fish_indent -w`, and the root prompt in `fish_config`) fail
  as root on either library. A run in which `string.fish`,
  `string-advanced.fish` or `regex-import.fish` did not run, or fewer than
  150 checks ran, is a harness error, and so is a run that has not ended
  after 10 minutes (it names the checks that never finished).
- **Proof:** `loaded --lib libpcre2-32.so.0 --lib libpcre2-8.so.0` (fish
  links both; it asks for libpcre2-8 only if the linker kept it) on
  `fish -c 'string match -r "a(b+)" xabbc'`, whose output on cg-pcre2 must
  be `abb` and `bb`. Negative: with cg-pcre2's libpcre2-32 taken out of a
  copy of the swap directory, the loader falls back to the system's and
  `loaded` must fail on it.
- **Left out:** the `tests/pexpects/*.py` interactive tests (timing
  dependent, and they need pexpect), the self-skipping checks above, and
  fish's Rust unit tests (`cargo test`), a second build that reaches the
  same `string` code.
- **Time:** about 4 minutes each with `make consumers NAME=fish` on arm64 and on amd64 (16 vCPUs, building cg-pcre2
  included); the fish build (LTO) takes 61 s and 84 s, each run of the
  checks well under a minute. Far inside the check's 50 minutes, so the
  CI instance runs everything.
- **Packages:** `pkgconf` (pcre2-sys finds the system libraries),
  `libpcre2-32-0` (the baseline), `gettext` (`msgfmt`, for the default
  `localize-messages` feature), `python3` (the test driver), `binutils`
  (`readelf`), `posix-libc-utils` (`ldd`), `diffutils` and `git` (checks
  that require them).

`expected-failures.txt` is empty: every check passes on cg-pcre2.
