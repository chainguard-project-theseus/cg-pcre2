# suricata

Suricata's built-in unit tests (`suricata -u`) on cg-pcre2's
`libpcre2-8.so.0`. Suricata compiles a PCRE2 regex for the options of
almost every rule keyword, matches `pcre:` and `pcrexform` with
`pcre2_match` after `pcre2_jit_compile`, and limits each `pcre:` with
`pcre2_set_match_limit` and `pcre2_set_recursion_limit`, the old name of
the depth limit (16 imports).

- **Version.** Suricata 8.0.4, the release of Wolfi's `suricata-8.0.4-r2`:
  `suricata-8.0.4.tar.gz` from `www.openinfosecfoundation.org`, pinned by
  SHA-256 in `run.sh`. Wolfi ships Suricata prebuilt (no YAML on
  `wolfi-dev/os` main), but its binary has no unit tests, so `run.sh`
  builds it.
- **Build.** `./configure --enable-unittests` against Wolfi's `pcre2-dev`
  (configure reports `PCRE jit: yes`), with `--disable-af-xdp` (no libxdp
  headers in Wolfi), `--disable-suricata-update` and `--disable-shared`.
  The Rust part builds from the crates the tarball vendors (`rust/vendor`).
- **Proof.** `loaded` on `suricata -u -U '^DetectPcreParseTest01$'`, and
  the build must have `NEEDED libpcre2-8.so.0`. The binary is linked with
  `BIND_NOW`, so `LD_DEBUG=bindings` shows every import binding at start:
  `run.sh` checks that `pcre2_set_match_limit_8` and
  `pcre2_set_recursion_limit_8` bind to cg-pcre2's library (ids
  `bind/<symbol>`).
- **What runs.** The whole suite (2586 tests, about a second), twice: on
  the system libpcre2-8 (the baseline, printed in the log), then with
  `LD_LIBRARY_PATH=$CG_PCRE2_LIB`. The suite includes all the tests in
  scope: the `pcre:` keyword tests (`DetectPcre*`, 31), `pcrexform`
  (`DetectTransformPcrexform*`) and the single-pattern matchers
  (`UtilSpm*`). It also covers the keyword parsers (`DetectBytetest*`,
  `DetectFlowbits*`, `DetectThreshold*` and the rest), which all match
  their arguments with PCRE2. `SURICATA_UNITTESTS=REGEX` narrows the run
  to `-U REGEX`. `run.sh` fails, rather than passing quietly, if the full
  run has fewer than 2500 tests or 30 `DetectPcre` tests.
- **Limits.** Every `DetectPcre*` test goes through `DetectPcreParse`,
  which sets the match limit (3500) and the recursion limit (1500). No
  unit test trips a limit.
- **Test ids.** The test's name (its first word). `NAME:crash` means the
  run died without a summary, after test `NAME`.
- **Left out.** Suricata's pcap and rule-based suites (`suricata-verify`,
  a separate repository), and ET Open as a rule corpus.
- **Time.** 1m47s for the consumers check's `large` instance, cg-pcre2's
  build included. Most of it is the build. Both runs of the suite take
  seconds, so CI runs the whole suite. The GCE builders (`make consumers
  NAME=suricata`) run the same thing.
- **Packages.** `yaml-dev`, `jansson-dev` and `libpcap-dev` (required),
  `zlib-dev`, `lz4-dev`, `libcap-ng-dev`, `libmagic-dev`, and `binutils`
  (`readelf`).

`expected-failures.txt`: `SCLogTestInit02`, a logging-module test that
also fails in the baseline run on Wolfi's libpcre2-8.
