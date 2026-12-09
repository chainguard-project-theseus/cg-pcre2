# tshark

Wireshark's `tshark` on cg-pcre2's `libpcre2-8.so.0`. In Wolfi's
`tshark-4.4` 4.4.19-r1, built with LTO, only libwsutil links libpcre2-8:
its `ws_regex_*` (`wsutil/regex.c`) imports the family's 8 names,
`pcre2_config` included, which `tshark -v` uses to report the PCRE2 it
runs on. `tshark`, `libwireshark` and `dumpcap` have no `NEEDED
libpcre2-8.so.0` of their own (4.4.19-r0's `dumpcap` had one).

- **Mode:** Wolfi's prebuilt binaries. A differential: the display-filter
  `matches` operator, which compiles and matches through `ws_regex_*`,
  over a small capture, once on the system libpcre2-8 and once with
  `LD_LIBRARY_PATH=$CG_PCRE2_LIB`.
- **Version:** Wireshark 4.4.19, Wolfi's `tshark-4.4` package
  (4.4.19-r1), installed through `packages`. `run.sh` logs which of
  `dumpcap`, `tshark`, `libwireshark` and `libwsutil` link libpcre2-8.
- **Fixture:** `packets.txt`, a hex dump of three payloads (an HTTP
  request, `Hello World from cg-pcre2`, `user=alice id=4711`), which
  Wolfi's `text2pcap -u` wraps into UDP frames 1 to 3.
- **Tests:**
  - `tshark-v`: on cg-pcre2, `tshark -v` exits 0 and prints cg-pcre2's version
    string as its runtime PCRE2 ("with PCRE2 10.49 2026-09-28 (cg)").
  - `tshark-matches-<case>`: seven `matches` filters (a match, an
    anchored field match, a class, no match, case-sensitive with and
    without a match, caseless) must select the same frames on cg-pcre2 as
    on the system library. Each case also names the frames it must
    select, checked on the system library so that the fixture means
    what it says. Wireshark's `matches` is caseless by default, so the
    case-sensitive cases say `(?-i)`.
  - `dumpcap-v`: `dumpcap -v` exits 0 on cg-pcre2, run only when `dumpcap`
    links libpcre2-8; otherwise skipped with a logged reason.
- **Proof:** `loaded` on `tshark -v` (and on `dumpcap -v` when it is
  tested). `run.sh` fails if `tshark` does not load libpcre2-8 at all.
- **Time:** about 30 s in the check's `tshark` instance (`medium`),
  building cg-pcre2 and installing the package included, so the CI
  instance runs everything and needs no subset.
- **Packages:** `tshark-4.4` (`tshark`, `text2pcap`) and `binutils`
  (`readelf`).

`expected-failures.txt` is empty: every case passes on cg-pcre2.
