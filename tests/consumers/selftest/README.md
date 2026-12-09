# selftest

The harness's own test, so `ci/consumers.sh` can be checked before any
real consumer lands. No consumer is built: Wolfi's prebuilt GNU grep,
linked against the real libpcre2-8, runs `grep -P` with cg-pcre2's library
on `LD_LIBRARY_PATH`.

- `loaded` proves grep initialized cg-pcre2's `libpcre2-8.so.0`.
- A few patterns in the C and C.UTF-8 locales: literals, `.`, anchors,
  `\d` and `\b`, inline options, POSIX classes, `-o`, `-c`, `-v`, `-x`,
  `-w`, a Unicode property, UTF-8 caseless matching and a compile error
  text. Each id is compared on exit status and output.
- The helpers: `fetch` of a `file://` URL with the right SHA-256, refusal
  of a wrong one (no file kept), re-fetch of a tampered cached file;
  `loaded` refusing a program without libpcre2-8 and one that loaded the
  system libpcre2-8 instead of cg-pcre2's.

`expected-failures.txt` is empty. The negative `loaded` test uses a
program it builds with `cc`, not `/bin/true`, which links libpcre2-8
(through libselinux) once coreutils is installed.

`packages`: `grep`, `libpcre2-8-0` (the system library for the negative
`loaded` test) and `binutils` (`readelf`). It runs in seconds.
