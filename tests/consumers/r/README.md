# r

R's `perl = TRUE` regexes (`grepl`, `regexpr`, `gsub`, `strsplit`, ...) on
cg-pcre2's `libpcre2-8.so.0`. R imports 18 libpcre2-8 functions, among
them `pcre2_maketables` and `pcre2_set_character_tables` (used outside
UTF-8 locales), the JIT functions and JIT stack, and
`PCRE2_CONFIG_STACKRECURSE`.

- **Version:** R 4.6.2, the release Wolfi's `R` package (4.6.2-r0) is
  built from: `https://cloud.r-project.org/src/base/R-4/R-4.6.2.tar.gz`,
  pinned by SHA-256 in `run.sh` (the value in Wolfi's `R.yaml`).
- **Build:** Wolfi's `./configure` with `--enable-R-shlib`, against
  Wolfi's `pcre2-dev` (`--with-pcre2`, explicit), minus what no regex
  test reaches: X11, cairo, the image libraries, Tcl/Tk, Java, ICU,
  readline, NLS and the recommended packages. `make` builds R and its
  base packages in the source tree; the tests run from there.
  `libR.so` must have `NEEDED libpcre2-8.so.0`.
- **Proof:** `loaded` on `bin/R -e 'grepl("a", "a", perl = TRUE)'`, and
  `extSoftVersion()[["PCRE"]]` must name cg-pcre2.
- **Tests:** R's regex test scripts from `tests/`, each run twice, on
  Wolfi's libpcre2-8 and on cg-pcre2's, as R's `tests/Makefile` runs them
  (`R --vanilla`, `R_DEFAULT_PACKAGES=` and `LANGUAGE=en`). A test fails
  when its cg-pcre2 run errs where the system run did not, or prints
  something else (`R CMD Rdiff`, after dropping timings and the PCRE
  version suffix). The mode is a comparison with the system library, not
  a differential script: R's own scripts are the inputs.
  - `utf8-regex.R` and `PCRE.R`, R's `make check-devel` regexp tests,
    whole, in `C.UTF-8` (`utf8-regex.R` needs a UTF-8 locale; `run.sh`
    fails if it quit for want of one). PCRE.R also runs the JIT on and
    off. The id is the script name.
  - `reg-tests-2.R`, whole, in `LC_ALL=C`: the one regression script with
    `perl = TRUE` calls whose output R compares with a `.Rout.save`. The
    log shows each run's `Rdiff` against `reg-tests-2.Rout.save` (none
    today). The id is the script name.
  - `reg-tests-1a.R` to `reg-tests-1e.R`, in `LC_ALL=C` (so R hands PCRE
    its own `pcre2_maketables` tables), filtered by `perl-parts.R`: it
    evaluates every top-level expression in order, each on its own, and
    records what each expression whose source has a `perl =` argument
    printed, warned and raised. 21 such expressions at 4.6.2 (16 in
    `1a`, two in `1e`, one in each of the others; `1d`'s is a loop over
    every regex function with `fixed` and `perl` on and off). The id is
    `<script>:<line>`. A filter that finds fewer than 15 is a harness
    error.
- **Left out:** `reg-tests-3.R`, which the issue names, has no `perl`
  call at all (only TRE `grepl`s) and needs the recommended packages
  (CRAN, out of scope), so R itself drops it without them. The rest of
  R's suite: `make check` would take far longer and reaches PCRE only
  through the scripts above.
- **Time:** the whole instance of the consumers check (`large`, cg-pcre2's
  build included) took 2m42s, nearly all of it R's configure and build.
  On the 32-vCPU GCE builders the whole run took 3m19s on arm64
  and 6m01s on amd64 (cg-pcre2's build included; R's `make` alone 115 s and
  193 s). That is well inside the 50-minute limit, so CI runs the full
  set above and there is no subset.

`expected-failures.txt`: none.
