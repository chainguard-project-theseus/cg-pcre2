# libselinux

libselinux's file-context regexes and their serialization on cg-pcre2's
`libpcre2-8.so.0`. libselinux imports 12 libpcre2-8 functions and is the
only Wolfi consumer of `pcre2_serialize_*`: `sefcontext_compile` writes
each regex of a `file_contexts` precompiled into `file_contexts.bin`,
behind the `pcre2_config(PCRE2_CONFIG_VERSION)` string and an architecture
string, and `selabel_open` decodes the precompiled regexes only when both
match the library it runs on (`src/label_file.c`), recompiling from the
regex text otherwise. cg-pcre2 writes its own serialization format and
refuses libpcre2's (ABI-002), and reports a version string no libpcre2 has
(ABI-001), so the design relies on that check (design 3.2).

- **Mode:** a differential. libselinux has no test suite in its release
  tarball, so `run.sh` drives its own utilities.
- **Version:** libselinux 3.11, the release Wolfi's `libselinux` package
  (3.11-r2) is built from: the `libselinux-3.11.tar.gz` asset of the
  SELinux project's `3.11` GitHub release, pinned by SHA-256 in `run.sh`.
- **Build:** the top-level `make` with `USE_PCRE2=y` (upstream's
  default) against Wolfi's `pcre2-dev`, `src` and `utils` only, with
  `CFLAGS='-O2 -g'` in place of upstream's `-Werror` set (Wolfi passes
  its own CFLAGS too). `libselinux.so.1` must have
  `NEEDED libpcre2-8.so.0`; the utils run with the libselinux just built
  first on `LD_LIBRARY_PATH`.
- **Fixture:** `file-contexts.awk` turns the reference policy's `.fc`
  module files into a `file_contexts`: refpolicy 2.20260922 (the
  `refpolicy-2.20260922.tar.bz2` asset of its GitHub release, pinned by
  SHA-256), every spec that needs no m4 beyond `gen_context()`. That is
  5336 specs, 3407 of them regexes. `run.sh` fails with fewer than 200
  regex specs. The fixture is made at run time rather than checked in
  because the reference policy is GPL-2.0 and this repository is
  Apache-2.0.
- **Cases:** every path in `paths.txt` (162 paths, with their file
  types) is looked up with `selabel_lookup -r -b file -f ... -k PATH -t
  MODE`, once per case, and each case's contexts must equal the
  reference's: the text `file_contexts` on the system libpcre2-8
  (157 paths get a context). An LD_PRELOAD shim (`count.c`) counts
  libselinux's `pcre2_compile` and `pcre2_serialize_decode` calls, which
  shows the path `selabel_open` took.

  | case | `.bin` written on | read on | must | result |
  |---|---|---|---|---|
  | control | system libpcre2-8 | system libpcre2-8 | decode | 432540 decodes, 0 compiles |
  | 1 `text` | (text file) | cg-pcre2 | compile from text | 6419 compiles, same contexts |
  | 2 `system-bin-on-cg-pcre2` | system libpcre2-8 | cg-pcre2 | recompile | 0 decodes, 6419 compiles, same contexts |
  | 3 `cg-pcre2-bin-on-cg-pcre2` | cg-pcre2 | cg-pcre2 | decode | 432540 decodes, 0 compiles, same contexts |
  | 4 `cg-pcre2-bin-on-system` | cg-pcre2 | system libpcre2-8 | recompile | 0 decodes, 6419 compiles, same contexts |

  So libselinux checks the version string before it decodes (design 3.2
  holds): a libpcre2 `.bin` never reaches cg-pcre2's decoder, and a cg-pcre2
  `.bin` never reaches libpcre2's. The strings differ in length
  (`10.49 2026-09-28` against `10.49 2026-09-28 (cg)`), so
  libselinux takes its silent mismatch branch and logs no warning. The
  counts are sums over the 162 lookup processes. Failing ids:
  `<case>.contexts` (a context differs, or a lookup failed or crashed),
  `<case>.path` (the wrong path), `cg-pcre2-bin.compile`
  (`sefcontext_compile` failed on cg-pcre2).
- **Proof:** `loaded` on `selabel_lookup` with the text file.
- **Left out:** the other libselinux utilities (`matchpathcon`,
  `selabel_lookup_best_match`, ...), which go through the same
  `selabel_lookup` code, and validation against a loaded policy (`-v`,
  `-p`), which needs SELinux on the host.
- **Time:** 19 s with `make consumers
  NAME=libselinux` on arm64 and 31 s on amd64 (GCE builders, 32 vCPUs; the
  whole run, with cg-pcre2's library already built). The build
  takes seconds, the 972 lookups most of the rest. The check's `large`
  instance also builds cg-pcre2 first, a few minutes, well inside its limit.
- **Packages:** `libsepol-dev` (`sefcontext_compile`), `pkgconf`,
  `libpcre2-8-0` (the system library), `bzip2` (the refpolicy tarball)
  and `binutils` (`readelf`).

`expected-failures.txt` is empty: all four cases pass.
