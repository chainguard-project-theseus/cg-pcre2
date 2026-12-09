# modsecurity

libmodsecurity v3's regex tests and the OWASP CRS regression tests on
cg-pcre2's `libpcre2-8.so.0`. libmodsecurity compiles `@rx`, `@rxGlobal`,
`@verifyCC` and the other regex operators with `pcre2_compile`, tries
`pcre2_jit_compile`, matches with `pcre2_match` or `pcre2_jit_match`, and
sets `pcre2_set_match_limit` from `SecPcreMatchLimit` (12 imports).

- **Mode:** the upstream test suites, plus the CRS regression tests
  through libmodsecurity's C API.
- **Version:** libmodsecurity 3.0.17, the release of Wolfi's
  `modsecurity-3.0.17-r1`: `modsecurity-v3.0.17.tar.gz` from the GitHub
  release (it carries the test cases and the SecLang test submodule),
  pinned by SHA-256 in `run.sh`. CRS 4.30.0, the release of Wolfi's
  `owasp-modsecurity-crs-4`: GitHub's `v4.30.0` tag archive.
- **Build:** `./configure` with Wolfi's options minus the optional
  libraries (Lua, GeoIP, MaxMind, curl, LMDB, ssdeep), whose tests skip
  without them, against Wolfi's `pcre2-dev`. PCRE2 is libmodsecurity's
  default; `run.sh` checks configure found it and that
  `libmodsecurity.so.3` has `NEEDED libpcre2-8.so.0`.
- **Proof:** `loaded` on `unit_tests` with the `@rx` cases (a libtool
  wrapper that runs the real program), and on `crs.py`'s Python process,
  which loads `libmodsecurity.so.3` with `ctypes`.
- **What runs.** Each part runs twice: on the system libpcre2-8 (the
  baseline, printed in the log), then with `LD_LIBRARY_PATH=$CG_PCRE2_LIB`.
  - `test/unit_tests` on every operator file of the SecLang tests
    (`test-cases/secrules-language-tests/operators/*.json`), among them
    `rx`, `rxGlobal`, `verifyCC`, `verifyCPF`, `verifySSN` and
    `verifySVNR`. The other operators cost little and some (`@pm`,
    `@validateUrlEncoding`) share the same request paths. Ids are
    `unit/OPERATOR:N`, the Nth case of the file. `run.sh` stops if fewer
    than 1000 cases ran.
  - `test/regression_tests` on every case of `test-cases/regression`, one
    case per process. `@rx` is SecLang's default operator, so nearly every
    file runs regexes, including the transformation, `ctl`, collection and
    request body tests. Ids are `regression/FILE:N`, where N is
    `regression_tests`' number for a test title within the file (it sorts
    the titles, and the tests that share a title run together). A failed
    test whose report gives a reason is `regression/FILE:N:WANT>GOT`, the
    `cksum` CRCs of that reason (the check and what the test expects,
    libpcre2's answer) and of the debug and error logs of cg-pcre2's run,
    timestamp ids normalized, so `expected-failures.txt` pins both
    answers. A title's cases all print a result: any `FAIL` fails it. A
    crash or timeout keeps `regression/FILE:N:CRASH`, no result `:NONE`,
    and a non-zero exit with no `FAIL` line `:EXITrc`, never paired.
    `run.sh` stops if fewer than 700 cases ran.
  - The CRS regression tests (`tests/regression/tests/**/*.yaml`, as
    go-ftw reads them) through `crs.py`: one libmodsecurity rule set with
    ModSecurity's recommended configuration and CRS at paranoia level 4
    with the settings of CRS's `tests/regression/README.md`. Each stage of
    each test goes through a transaction, from connection to logging, and
    `crs.py` records the rule ids ModSecurity logged. A CRS rule whose
    detections differ from the system library's in any stage is a failing
    id. The run is done twice: with the recommended configuration's
    `SecPcreMatchLimit 1000` (ids `crs/RULE:SYSTEM>CG-PCRE2:CRC`) and
    without it (ids `crs-nolimit/RULE:SYSTEM>CG-PCRE2:CRC`), so a limit
    difference and a matching difference show apart. The pair is the
    number of stages that logged the rule only on the system library, then
    only on cg-pcre2, and the CRC-32 of those stages' sorted `STAGE
    lost|gained` lines, so `expected-failures.txt` pins which stages
    differ. On the system library at least 95% of the stages with log
    expectations must meet them, or `run.sh` stops: that keeps `crs.py`
    honest about building realistic requests.
- **Left out:** go-ftw itself, which needs a web server in front of
  libmodsecurity (the C API gives the same transaction phases without
  one); the tests of the optional libraries; and the 16- and 32-bit
  libraries, which libmodsecurity does not use.
- **Time:** 2m28s for the consumers check's `large` instance, cg-pcre2's
  build included. The build takes 25 s, and each CRS pass 9 s on libpcre2
  and 26 s on cg-pcre2 (5199 stages). CI runs everything, and so do the
  GCE builders (`make consumers NAME=modsecurity`).
- **Packages:** `yajl-dev` (the test programs read their JSON with YAJL),
  `libxml2-dev` (the XML body processor some regression tests use),
  `py3-pyyaml` (`crs.py`), `binutils` (`readelf`).

`expected-failures.txt`: 18 ids, all about the match limit (the
`crs-nolimit/` run has no differences):

- 3 regression tests that want `MATCH_LIMIT` from `(w+)+$` under
  `SecPcreMatchLimit 2`. The linear-time engine answers under any limit
  of 1 or more (ABI-013).
- 14 CRS rules that detect more on cg-pcre2. libpcre2 trips
  `SecPcreMatchLimit 1000` on their regexes for some payloads, and each of
  these regexes runs on cg-pcre2's linear-time engine (ABI-013), 932236,
  932238 and 932250 since a multiline `^` followed by a command qualifies.
  932236 also loses two stages, 942521-16 and 942522-8, whose 2,484-byte
  value is long enough for its pattern (about 4,200 NFA states) that the
  call runs on the backtracking matcher instead, which trips the limit at
  ABI-004's counts as libpcre2's interpreter does, where libpcre2's JIT
  matches (ABI-013's other direction).
- `crs/200005`, the "internal error flagged" rule, which libpcre2's
  limit error raises in one stage and cg-pcre2's does not (ABI-013,
  ABI-004).

libmodsecurity runs each regex through libpcre2's JIT, whose match
limit counts differ from its interpreter's: for rule 932236 on `time
curl coreruleset.org`, the JIT needs a limit of 223 and the interpreter
1085.
