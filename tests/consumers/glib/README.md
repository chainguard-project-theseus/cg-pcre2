# glib

GLib's GRegex on cg-pcre2's `libpcre2-8.so.0`. GLib imports 25 libpcre2-8
functions, among them `pcre2_dfa_match`, `pcre2_set_bsr`,
`pcre2_set_newline`, `pcre2_substring_nametable_scan` and the JIT
functions, and maps 132 error codes to its own.

- **Version:** GLib 2.90.1, the release Wolfi's `glib` package
  (2.90.1-r0) is built from:
  `https://download.gnome.org/sources/glib/2.90/glib-2.90.1.tar.xz`,
  pinned by SHA-256 in `run.sh` (the one GNOME's `.sha256sum` lists).
- **Build:** `meson setup --wrap-mode=nofallback`, so meson must find
  Wolfi's `pcre2-dev` through pkg-config and never builds the bundled
  pcre2 wrap (`run.sh` checks the configure log), with the optional
  features off (introspection, docs, libmount, selinux, sysprof, libelf,
  nls, xattr). Only three targets are built: `glib/tests/regex`,
  `glib/tests/autoptr` and `gobject/tests/boxed`, with the `libglib-2.0`
  and `libgobject-2.0` they link. GRegex calls `pcre2_jit_compile` when it
  can, as Wolfi's glib does; cg-pcre2's JIT functions run the interpreter.
- **Tests:** every case of `glib/tests/regex` (857: compile, compile
  errors and their codes, match, `match_all` through `pcre2_dfa_match`,
  partial matching, named and duplicate-named groups, split, replace,
  escaping, newline and BSR options), plus the GRegex cases of the other
  two programs (`/autoptr/g_regex`, `/boxed/regex`, `/boxed/matchinfo`):
  861 in all. Each case runs in its own process (`PROGRAM --tap -p PATH`),
  because a failed GTest assertion aborts the whole program and would hide
  the cases after it; a case passes when it exits 0 and prints `ok`. The
  cases run twice: first on Wolfi's libpcre2-8, whose failures are printed
  as the baseline (none today), then with `LD_LIBRARY_PATH=$CG_PCRE2_LIB`,
  whose failures go to the harness with their output in the log. A case
  that fails a `g_assert_error` is `PATH:WANT>CODE:CRC`: the error code it
  wants (libpcre2's), the code GLib reported on cg-pcre2 and the `cksum`
  CRC of its message, so `expected-failures.txt` pins both answers.
- **Proof:** `loaded` on `glib/tests/regex -p /regex/new/1`: the test
  program loads the built `libglib-2.0` (by RUNPATH), which loads cg-pcre2's
  `libpcre2-8.so.0`.
- **Left out:** the rest of GLib's suite, which does not reach GRegex
  except `gio/tests/gdbus-sasl` (one `g_regex_match_simple` on a test
  string), not worth building gio for.
- **Time:** under a minute on an 8-core arm64 machine: configure and the
  build take most of it, each run of the 861 cases a few seconds.

`expected-failures.txt`: one cg-pcre2 bug, `PCRE2_INFO_MAXLOOKBEHIND`.
Remove its line when the harness prints its `NOTICE`.
