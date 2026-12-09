# postgis

PostGIS's PCRE2 use on cg-pcre2's `libpcre2-8.so.0`. Only the
`address_standardizer` extension links libpcre2-8, and only
`parseaddress-api.c` calls it: `parseaddress()` compiles and matches the
regexes that split a one-line US/Canadian address into number, street,
city, state, zip and country. It is the whole of the SQL function
`parse_address()`, and the step of the one-line `standardize_address()`
that splits an address into its micro and macro parts.

- **Mode:** upstream's `parse_address` cases plus a differential, without
  PostgreSQL. A server, `CREATE EXTENSION` and the regression harness
  would take most of the run and add nothing to the regex path, which
  needs no database state: `parseaddress()` uses only `palloc`-style
  allocation. `run.sh` therefore compiles `parseaddress-api.c` and
  `hash.c` from the release with a stub `postgres.h` (`shim/`: `palloc0`,
  `pstrdup` and `elog` on the C library) and the driver
  `parse_address.c`, which runs each stdin line through
  `parseaddress()` as `address_parser.c` does and prints the record as
  PostgreSQL prints it.
- **Version:** PostGIS 3.6.4, the release Wolfi's `postgis-18` package
  (3.6.4-r7) builds: `download.osgeo.org`'s tarball, pinned by SHA-256 in
  `run.sh`, built with `-DPCRE_VERSION=2` (what PostGIS's configure
  defines with Wolfi's `pcre2-dev`) against Wolfi's `pcre2-dev`.
- **Tests:**
  - `parse:N`: the 49 inputs of `test-parseaddress.sql.in`'s
    `test_parse_address` table (line N of its COPY block), each record
    compared with upstream's expected one. They run on the system
    libpcre2-8 first, whose failures are printed as the baseline (none
    today), then on cg-pcre2.
  - `std:N`: a differential over the 109 `standardize_address` and
    `parse_address` inputs of `test-standardize_address_1.sql.in` and
    `_2.sql.in` (micro and macro parts joined by ", ", as the one-line
    form receives them): line N's record on cg-pcre2 must equal the system
    libpcre2-8's.
- **Proof:** `loaded` on the driver parsing one address, and the driver
  must have `NEEDED libpcre2-8.so.0`.
- **Left out:** the rest of `standardize_address()` (the lexicon,
  gazetteer and rules tables, which do not use PCRE2) and the rest of
  PostGIS, which does not link libpcre2-8.
- **Time:** the check's `postgis` instance (`medium`) takes 30 s, building
  cg-pcre2, one download and three C files included. Far inside its 20
  minutes, so the CI instance runs everything and needs no subset.
- **Packages:** `binutils` (`readelf`). The check's environment has the
  compiler and `pcre2-dev`.

`expected-failures.txt` is empty: every case passes on cg-pcre2.
