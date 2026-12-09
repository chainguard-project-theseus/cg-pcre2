# qt

Qt's `QRegularExpression` on cg-pcre2's `libpcre2-16.so.0`. Qt is the main
Wolfi consumer of the 16-bit library (qt5-qtbase, qt6-qtbase): `QString`
is UTF-16, and libQt6Core imports 15 `pcre2_*_16` functions:
`pcre2_compile_16`, `pcre2_match_16`, `pcre2_jit_compile_16`, the JIT
stack functions (`pcre2_jit_stack_create_16`, `_assign_16`, `_free_16`),
`pcre2_pattern_info_16` (capture count, newline, `JCHANGED`, the name
table, `MAXLOOKBEHIND`), the match data and context functions,
`pcre2_get_ovector_pointer_16` and `pcre2_get_error_message_16`. Qt 6.12
calls `pcre2_match_16`, not `pcre2_jit_match_16`: with a JIT-compiled
pattern, libpcre2 runs the JIT code from `pcre2_match_16`.

- **Mode:** the upstream test, `tst_qregularexpression`.
- **Version:** qtbase 6.12.0, the tag Wolfi's `qt6-qtbase` package
  (6.12.0-r1) checks out (`v6.12.0`): GitHub's tag archive of
  `qt/qtbase` (`codeload.github.com`), pinned by SHA-256 in `run.sh`.
- **Build:** CMake and Ninja as Wolfi's `qt6-qtbase.yaml` (journald and
  `reduce_relocations` off; no LTO here, for build time), with
  `-DFEATURE_system_pcre2=ON`, so Qt finds Wolfi's `pcre2-dev`
  (`FindWrapSystemPCRE2`, `libpcre2-16`) instead of building its bundled
  `3rdparty/pcre2`. The modules and features no `QRegularExpression` test
  reaches are off (gui, widgets, network, sql, xml, dbus, printsupport,
  concurrent, glib, ICU, zstd), and only the `tst_qregularexpression`
  target is built, with the QtCore and QtTest it links. `run.sh` fails
  unless `QT_FEATURE_system_pcre2` is on, `libQt6Core.so.6` has `NEEDED
  libpcre2-16.so.0`, and it imports `pcre2_compile_16`,
  `pcre2_match_16`, `pcre2_jit_compile_16`, `pcre2_jit_stack_assign_16`
  and `pcre2_pattern_info_16`.
- **Tests:** every function of `tst_qregularexpression` (25: validity,
  pattern options, normal, partial and global matching, named captures,
  the `(?J)` option, escaping, wildcards, serialization, thread safety,
  JIT stack usage, ...), each in its own process (`tst_qregularexpression
  FUNCTION`), so that a crash ends only its own function: 335 passes per
  run, `initTestCase` and `cleanupTestCase` counted per process (fewer
  than 300 on the system library is a harness error). They run four
  times: on Wolfi's libpcre2-16 with Qt's JIT on and off, whose failures
  are printed as the baseline, then with `LD_LIBRARY_PATH=$CG_PCRE2_LIB`,
  JIT on and off. The test turns the JIT on itself
  (`QT_ENABLE_REGEXP_JIT=1`) unless the variable is set; `run.sh` sets
  it to 1 and to 0. A failing id is `FUNCTION(TAG)` with the JIT on and
  `nojit:FUNCTION(TAG)` with it off, for a `FAIL!` or `XPASS` row, the
  data tag's blanks made `_`. It is the function's name alone when its
  process ended without QTest's totals (a crash or a 10-minute timeout),
  or exited non-zero with no failed row (a crash at exit). Before the
  runs, a self-check feeds the same reader a stand-in program with one
  case of each, and a clean function, and fails unless it gets exactly
  those four ids.
- **The JIT path:** `count.c`, preloaded, counts libQt6Core's
  `pcre2_jit_compile_16` and `pcre2_match_16` calls (atomically, with the
  real functions looked up once under `pthread_once`, so that it adds no
  data race to Qt's `threadSafety` test), and after each JIT compile
  that returns 0 asks for `PCRE2_INFO_JITSIZE`. Each test
  process writes its counts with `pcre2_config_16(PCRE2_CONFIG_JIT)` and
  `PCRE2_CONFIG_VERSION`. On cg-pcre2 with the JIT on, `run.sh` fails
  unless Qt made JIT compiles, every one returned 0 with `JITSIZE` above
  0 (design 4.7), `PCRE2_CONFIG_JIT` is 1 and every process's version
  names cg-pcre2; with the JIT off, Qt must make no JIT compile. The
  baseline must make JIT compiles too (the real JIT, on both arm64 and
  amd64). Each run makes about 780 JIT compiles and 350,000 matches.
  cg-pcre2 never returns `PCRE2_ERROR_JIT_STACKLIMIT` (ABI-008), so Qt's
  fallback that creates a JIT stack (`pcre2_jit_stack_create_16`) does
  not run on it.
- **Proof:** `loaded --lib libpcre2-16.so.0` on `tst_qregularexpression
  regularExpressionMatch`: the test program loads the built
  `libQt6Core.so.6` (by RUNPATH), which loads cg-pcre2's
  `libpcre2-16.so.0`. A negative check follows: with cg-pcre2's
  `libpcre2-16.so*` taken out of a copy of the swap directory, the
  loader takes the system's `/usr/lib/libpcre2-16.so.0`, and `loaded`
  must fail on it.
- **Left out:** the rest of qtbase's tests. `QString`'s and
  `QStringList`'s regex overloads (`tst_qstring`, `tst_qstringlist`) go
  through the same `QRegularExpression` calls; building them adds time
  and no new libpcre2-16 call.
- **Time:** about 2.5 minutes for `make consumers NAME=qt` on a 16-vCPU
  machine (arm64 2m 24s, amd64 2m 49s), cg-pcre2's
  build included; `run.sh` itself 76 s on arm64 and 99 s on amd64
  (configure 9 to 16 s, the build 45 to 59 s, the four runs about 5 s
  each). The check's `large` instance (8 vCPU) builds slower but far
  inside its 50 minutes, so it runs everything.
- **Packages:** `cmake` and `samurai` (the build, as in Wolfi's: Wolfi's
  `ninja-build` keeps its `ninja` off `PATH`), and `libpcre2-16-0` (the
  system library of the baseline and the negative check).

`expected-failures.txt` is empty: every function passes on cg-pcre2, with
the JIT on and off.
