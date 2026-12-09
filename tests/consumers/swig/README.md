# swig

SWIG's regex renaming on cg-pcre2's `libpcre2-8.so.0`. SWIG matches and
substitutes with libpcre2-8 when it generates wrappers: the
`%(regex:/pattern/replacement/)s` rename encoder, and the `regexmatch` and
`notregexmatch` filters of `%rename` (`Source/Swig/misc.c` and
`naming.c`): 8 imports. The generated code is where a regex difference
would show.

- **Mode:** the upstream test suite (Examples/test-suite), plus a
  comparison of the generated code.
- **Version:** SWIG 4.5.1, the tag Wolfi's `swig` package (4.5.1-r0)
  builds: GitHub's `v4.5.1` tag archive (`codeload.github.com`), pinned by
  SHA-256 in `run.sh`.
- **Build:** `autogen.sh` and `./configure --without-alllang
  --with-python3=python3.13` against Wolfi's `pcre2-dev` (`run.sh` checks
  `HAVE_PCRE` in `swigconfig.h`); only the `swig` binary is built, and it
  must have `NEEDED libpcre2-8.so.0`. Python is the one target language:
  it is in Wolfi as `python-3.13-base-dev`, and the regex runs in SWIG,
  not in the target language.
- **Tests:** every test-suite case whose interface file uses `regex:` or
  `regexmatch` (four today: `rename_camel`, `rename_pcre_encoder`,
  `rename_pcre_enum` and `template_advanced_rename`), each made with the
  Python test-suite Makefile (`<case>.cpptest`: SWIG generates the
  wrapper, it is compiled into a module, and `<case>_runme.py` runs when
  there is one). They run on Wolfi's libpcre2-8 first, whose failures are
  printed as the baseline (none today), then with
  `LD_LIBRARY_PATH=$CG_PCRE2_LIB`: a failed case is the id `<case>`. Then
  each case's generated `<case>_wrap.cxx` and `<case>.py` from cg-pcre2 must
  be byte-identical to the baseline's, or the id is `<case>:wrapper`.
- **Proof:** `loaded` on `swig -pcreversion`, whose output must name
  cg-pcre2.
- **Left out:** the rest of the test suite and the other target languages,
  which do not reach the regex code.
- **Time:** the check's `swig` instance (`large`) takes 53 s, building
  cg-pcre2 and SWIG included. Far inside its 50 minutes, so the CI instance
  runs everything and needs no subset.
- **Packages:** `autoconf`, `automake`, `bison` (as in Wolfi's build),
  `python-3.13-base-dev` (not `python-3.13-dev`, whose `python3` clashes
  with the one glib's packages pull in) and `binutils` (`readelf`).

`expected-failures.txt` is empty: every case passes on cg-pcre2, and the
generated code is the same.
