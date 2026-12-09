# systemd

systemd's PCRE2 use on cg-pcre2's `libpcre2-8.so.0`. systemd is the one
consumer with no `DT_NEEDED` on libpcre2-8: `libsystemd-shared` `dlopen`s
`libpcre2-8.so.0` (an optional dependency in its `.note.dlopen`) and
`dlsym`s seven `_8` names without a version (`src/shared/pcre2-util.c`),
so the APKINDEX scan cannot see it. Its user-facing regex is `journalctl
--grep`.

- **Mode:** a differential, with Wolfi's prebuilt binaries. Building
  systemd needs meson, clang, bpftool and some 40 other build
  dependencies, and its regex code has no test suite of its own beyond
  what the differential runs; the binaries Wolfi ships are the ones
  cg-pcre2 would meet.
- **Version:** systemd 262.1, Wolfi's `systemd` and
  `systemd-journal-remote` packages (262.1-r1), installed through
  `packages`. `run.sh` prints `journalctl --version`.
- **The dlopen:** `run.sh` checks that neither `journalctl` nor
  `libsystemd-shared-262.so` has a `DT_NEEDED` on libpcre2, then proves
  the swap twice: `loaded` on `journalctl --grep` (the loader initialized
  cg-pcre2's library), and an `LD_DEBUG=files` run, whose log must show
  `libpcre2-8.so.0` "dynamically loaded by" `libsystemd-shared` and
  initialized from `$CG_PCRE2_LIB`.
- **The seven names:** `probe.c` does what `dlopen_pcre2()` does:
  `dlopen("libpcre2-8.so.0", RTLD_NOW|RTLD_NODELETE)`, then `dlsym` of
  `pcre2_match_data_create_8`, `pcre2_match_data_free_8`,
  `pcre2_code_free_8`, `pcre2_compile_8`, `pcre2_get_error_message_8`,
  `pcre2_match_8` and `pcre2_get_ovector_pointer_8`, with no version.
  Each must resolve, and `dladdr` must place it in cg-pcre2's library
  (failing id `dlsym.<name>`). The probe runs on the system library
  first, for the log.
- **The differential:** `run.sh` writes `messages.txt` (33 entries:
  ASCII, Latin, Greek, Cyrillic, CJK, emoji, a multi-line message, tabs,
  and three with invalid UTF-8, last) in journal export format, binary
  fields, and builds a journal file with
  `systemd-journal-remote --output=FILE --split-mode=none`, with no
  journald. Then for each of the 84 patterns in `patterns.txt` it runs
  `journalctl --file=FILE --grep=PATTERN -o short-iso --utc` with
  `SYSTEMD_COLORS=16` (so the match is highlighted from the ovector) on
  the system libpcre2-8 and on cg-pcre2, and compares stdout, stderr and
  the exit status (failing id `grep.<id>:SYSTEM>CG-PCRE2`, each
  output's `cksum` CRC, so `expected-failures.txt` pins the pair). The patterns cover literals,
  journalctl's smart case (it finds upper case with pcre2 itself) and
  `--case-sensitive`, anchors and multi-line messages, classes,
  quantifiers, lookaround, backreferences and conditionals, byte-wise
  case folding (systemd compiles without `PCRE2_UTF`), `(*UTF)` and
  `(*UCP)` patterns, a `(*UTF)` match on invalid UTF-8 (journalctl stops
  with the match error's text), and 17 invalid patterns, whose
  `pcre2_get_error_message` text journalctl prints.
- **Left out:** systemd's other regex users (`systemd-analyze` and
  `coredumpctl` have none; `journalctl --grep` is the PCRE2 path).
- **Time:** 15 s with `make consumers
  NAME=systemd` on arm64 and 19 s on amd64 (GCE builders, 32 vCPUs; the
  whole run, with cg-pcre2's library already built). Installing the
  packages takes most of it. The check's `medium` instance also builds
  cg-pcre2 first, a few minutes, well inside its limit.
- **Packages:** `systemd`, `systemd-journal-remote`, `libpcre2-8-0` (the
  system library the differential compares with) and `binutils`
  (`readelf`).

`expected-failures.txt`: one documented deviation. `^(a+)+$` on 64 a's
and a b trips libpcre2's match limit, and journalctl prints "Pattern
matching failed: match limit exceeded"; cg-pcre2 runs the regular pattern on
its linear-time engine and finds no match (ABI-013).
