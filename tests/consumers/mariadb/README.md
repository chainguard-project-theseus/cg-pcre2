# mariadb

MariaDB's server `REGEXP`, `RLIKE`, `REGEXP_REPLACE`, `REGEXP_INSTR` and
`REGEXP_SUBSTR` on cg-pcre2's `libpcre2-8.so.0`: the 8-bit path of
`mariadbd`, which imports 13 libpcre2-8 functions and compiles with
`PCRE2_UCP`, `PCRE2_UTF` and the `default_regex_flags` options
(`PCRE2_EXTENDED_MORE`, ...).

- **Version:** MariaDB 13.1.1, the release Wolfi's `mariadb-13.1` package
  (13.1.1-r2, the newest of Wolfi's 13 `mariadb-*` streams) is built from
  (Wolfi checks out the `mariadb-13.1.1` tag; this uses the source
  tarball, which carries the submodules):
  `https://archive.mariadb.org/mariadb-13.1.1/source/mariadb-13.1.1.tar.gz`,
  pinned by SHA-256 in `run.sh` (the value in MariaDB's `sha256sums.txt`).
- **Build:** cmake and ninja (samurai) as in Wolfi's `mariadb-13.1.yaml`:
  `-DWITH_PCRE=system` against Wolfi's `pcre2-dev` (`run.sh` checks the
  cache), the system OpenSSL and zlib, `MinSizeRel`. Kept small: a first
  configure lists the plugins, and every one it would build as a loadable
  module is then turned off (`-DPLUGIN_<name>=NO`), as are perfschema,
  feedback, Galera, the embedded server, mariabackup and the unit tests.
  `mariadbd` must have `NEEDED libpcre2-8.so.0`.
- **Proof:** `loaded` on the built `mariadbd --version`. The test servers
  also run under `LD_DEBUG=libs` (`--mysqld-env`), and `run.sh` checks
  that every one initialized `libpcre2-8.so.0` from `$CG_PCRE2_LIB` only.
- **Tests:** `mysql-test-run` on `main.func_regexp_pcre` (PCRE2's
  features through SQL: Unicode and case folding, the `default_regex_flags`
  options, `REGEXP_REPLACE` with back references, `REGEXP_INSTR`,
  `REGEXP_SUBSTR`, error messages) and `main.func_regexp` (`REGEXP` over
  the server's character sets, `include/ctype_regex.inc`). They run
  twice: first with the system libpcre2-8, whose failures are printed as
  the baseline (none today), then with `--mysqld-env=LD_LIBRARY_PATH=$CG_PCRE2_LIB`,
  so only the servers get cg-pcre2. A test that does not pass on cg-pcre2
  (fail, a failed try before a pass, skipped) fails with its MTR name.
- **Left out:** `main.func_regexp_pcre_debug` needs a debug server
  (`have_debug.inc`), a second, slower build; it would test
  `DBUG_EXECUTE_IF` hooks around the same calls. The POSIX tools:
  `mariadb-test` (MTR's own client, for `--replace_regex`) and
  `mariadb-import` use `libpcre2-posix`. The POSIX path is outside this
  test's scope, so `mariadb-test` and `mariadb-import` stay on the system
  library here.
- **Time:** the whole instance of the consumers check (`large`, cg-pcre2's
  build included) took 3m41s, nearly all of it the server's build. On
  the 32-vCPU GCE builders the whole run took 2m49s on arm64
  and 4m09s on amd64 (the server's build alone 74 s and 152 s). That
  is well inside the 50-minute limit, so CI runs both tests and there is
  no subset.

`expected-failures.txt`: none.
