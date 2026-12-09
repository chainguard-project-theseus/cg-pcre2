# gdal

GDAL's SQLite `REGEXP` function on cg-pcre2's `libpcre2-8.so.0`. GDAL
registers `REGEXP` in its SQLite driver and in its SQLite SQL dialect
(`ogr/ogrsf_frmts/sqlite/ogrsqliteregexp.cpp`): `pcre2_compile` with no
options, `pcre2_jit_compile` when `PCRE2_CONFIG_JIT` says JIT is there,
`pcre2_match_data_create_from_pattern`, `pcre2_match` and
`pcre2_get_error_message` for the error text it hands to SQLite, with a
small pattern cache. GDAL imports 8 libpcre2-8 functions.

- **Version:** GDAL 3.13.3, the release Wolfi's `gdal` package
  (3.13.3-r5) is built from (Wolfi checks out the `v3.13.3` tag; this
  uses the release tarball of that tag):
  `https://github.com/OSGeo/gdal/releases/download/v3.13.3/gdal-3.13.3.tar.gz`
  and its autotest suite, `gdalautotest-3.13.3.zip`, both pinned by
  SHA-256 in `run.sh`.
- **Build:** cmake and ninja as in Wolfi's `gdal.yaml`, against Wolfi's
  `pcre2-dev` (`GDAL_USE_PCRE2=ON`; `run.sh` checks cmake found it), cut
  down to keep the build short: no optional raster or vector drivers but
  SQLite, no external libraries but SQLite3, PCRE2 and PROJ (required),
  and the Python bindings for autotest. zstd's cmake config is ignored, as
  it names a static library Wolfi does not ship (Wolfi's build deletes
  it). `libgdal.so` must have `NEEDED libpcre2-8.so.0`.
- **Proof:** `loaded` on the built `ogrinfo --version`, and
  `regexp-diff.py` prints the `libpcre2-8` its process mapped
  (`/proc/self/maps`), which `run.sh` checks for each run.
- **Tests:** two parts, each run on Wolfi's libpcre2-8 first and then on
  cg-pcre2's, with the build tree's Python bindings (`python3.13`).
  - autotest's one REGEXP test, `ogr/ogr_sqlite.py::test_ogr_sqlite_34`
    (match, no match, NULL operands, an invalid pattern, the pattern
    cache), with pytest. Its name has no "regexp", so `-k regexp` would
    select nothing; `run.sh` names it. A skip (REGEXP missing) is a
    harness error. The id is the pytest node id.
  - a **differential**, as autotest has no other REGEXP test and none for
    the SQL dialect: `regexp-diff.py` runs each case of
    `regexp-cases.txt` (130 subject and pattern pairs: classes,
    quantifiers, groups, back references, lookaround, recursion,
    conditionals, verbs, `(*UTF)` and `(*UCP)`, and 23 invalid patterns
    whose error text GDAL reports) as `SELECT 'subject' REGEXP
    'pattern'`, in a database of the SQLite driver and in the `SQLITE`
    dialect over a Memory datasource. A result (1, 0, NULL or the error
    message) that differs from the system run's fails, with id
    `regexp-diff:<sqlite|dialect>:<line>`.
- **Left out:** the other drivers (out of scope) and the rest of
  autotest, which does not reach PCRE2. pytest-env is not packaged in
  Wolfi, so `run.sh` sets the one variable of autotest's `pytest.ini` that
  matters here (`PROJ_NETWORK=OFF`) itself. Nor is pytest-xdist needed:
  `run.sh` replaces `pytest.ini`'s `addopts` (xdist's `--dist`, which pytest
  alone rejects) with its `--strict-markers`.
- **Time:** the whole instance of the consumers check (`large`, cg-pcre2's
  build included) took 4m23s, nearly all of it GDAL's build. On the
  32-vCPU GCE builders the whole run took 2m08s on arm64 and
  4m19s on amd64 (GDAL's build alone 88 s and 188 s). That is well
  inside the 50-minute limit, so CI runs both parts in full and there is
  no subset.

`expected-failures.txt`: none.
