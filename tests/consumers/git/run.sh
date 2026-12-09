#!/bin/sh
# tests/consumers/git/run.sh: git's PCRE tests on cg-pcre2 (README.md).
# Builds the git release Wolfi ships against Wolfi's pcre2-dev with
# USE_LIBPCRE2, proves the built git loads cg-pcre2's libpcre2-8.so.0, then
# runs the test scripts that exercise `grep -P` and `log -P` with
# LD_LIBRARY_PATH=$CG_PCRE2_LIB and appends each failing test as
# <script>.<number> (or <script> when the script dies) to $CG_PCRE2_FAILURES.
#
# CG_PCRE2_BASELINE=1 runs the same tests on the system libpcre2-8 instead and
# exits 77 (SKIP) with the failures in the log: how expected-failures.txt
# shows a test fails with the real libpcre2 too.
set -eu

version=2.56.0
sha256=26c56c296b38c0695b26fa95f475f1d01704d2d38e73465ca30b0b2f5dc789d3
tests="t7810-grep t7811-grep-open t7812-grep-icase-non-ascii t7813-grep-icase-iso t4202-log"
# Test prerequisites these scripts gate their PCRE tests on. A test skipped
# because one is missing is a harness error, not a pass.
required="PCRE LIBPCRE2 PCRE2_MATCH_INVALID_UTF GETTEXT GETTEXT_LOCALE GETTEXT_ISO_LOCALE PERL"

jobs=$(nproc 2>/dev/null || echo 4)
if [ "${CG_PCRE2_BASELINE:-}" = 1 ]; then
  lib=
  echo "BASELINE: the system libpcre2-8, not cg-pcre2's"
else
  lib=$CG_PCRE2_LIB
fi

# The Icelandic locales lib-gettext.sh looks for (GETTEXT_LOCALE,
# GETTEXT_ISO_LOCALE). localedef writes the system locale archive: root.
have_locale() { locale -a 2>/dev/null | grep -qix "$1"; }
have_locale is_IS.utf8 || localedef -i is_IS -f UTF-8 is_IS.UTF-8
have_locale is_IS.iso88591 || localedef -i is_IS -f ISO-8859-1 is_IS.ISO-8859-1
for l in is_IS.utf8 is_IS.iso88591; do
  have_locale "$l" || { echo "run.sh: no $l locale (localedef needs root)" >&2; exit 1; }
done

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://www.kernel.org/pub/software/scm/git/git-$version.tar.xz" "$sha256")
xz -dc "$tarball" | tar -xf -
src=$CG_PCRE2_WORK/git-$version
cd "$src"

# Wolfi's git.yaml config.mak, except: gettext stays on (the GETTEXT test
# prerequisite; Wolfi sets NO_GETTEXT), and the parts no test here needs
# are off (curl, expat, openssl, the Rust subsystems, python).
cat > config.mak <<'MAK'
NO_SVN_TESTS=YesPlease
NO_REGEX=YesPlease
NO_SYS_POLL_H=1
ICONV_OMITS_BOM=Yes
INSTALL_SYMLINKS=1
USE_LIBPCRE2=YesPlease
NO_TCLTK=YesPlease
NO_GITWEB=YesPlease
NO_CURL=YesPlease
NO_EXPAT=YesPlease
NO_OPENSSL=YesPlease
NO_RUST=YesPlease
NO_PYTHON=YesPlease
MAK
echo "building git $version (make -j$jobs)"
start=$(date +%s)
make -j"$jobs" prefix=/usr all > "$CG_PCRE2_WORK/build.log" 2>&1 ||
  { tail -n 50 "$CG_PCRE2_WORK/build.log"; echo "run.sh: git build failed" >&2; exit 1; }
echo "built in $(($(date +%s) - start))s"
readelf -d git | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  { echo "run.sh: git is not linked against libpcre2-8" >&2; exit 1; }

# The proof the harness requires: git initializes cg-pcre2's library, both
# run directly and through the bin-wrappers the tests run.
if [ -n "$lib" ]; then
  sh "$CG_PCRE2_HARNESS" loaded ./git grep --no-index -P 'USE_LIBPCRE2\s*=' -- Makefile
  sh "$CG_PCRE2_HARNESS" loaded ./bin-wrappers/git grep --no-index -P 'x' -- Makefile
fi

failed() {
  echo "not ok $1: $2"
  echo "$1" >> "$CG_PCRE2_FAILURES"
}

cd t
for t in $tests; do
  id=${t%%-*}
  log=$CG_PCRE2_WORK/$t.log
  start=$(date +%s)
  rc=0
  LD_LIBRARY_PATH=$lib bash "./$t.sh" --root="$CG_PCRE2_WORK/trash" > "$log" 2>&1 || rc=$?
  echo "== $t: exit $rc in $(($(date +%s) - start))s, $(grep -c '^ok ' "$log") ok," \
    "$(grep -c '^not ok ' "$log") not ok, $(grep -c '^ok [0-9]* # skip ' "$log") skipped"
  # A required prerequisite missing would silently skip the PCRE tests.
  missing=$(sed -n 's/^ok [0-9]* # skip .*(missing \([^ )]*\).*$/\1/p' "$log" |
    tr ',' '\n' | sort -u)
  for p in $missing; do
    for r in $required; do
      [ "$p" != "$r" ] || {
        grep '^ok [0-9]* # skip ' "$log"
        echo "run.sh: $t skipped tests for want of $p" >&2
        exit 1
      }
    done
  done
  # Upstream's own known breakages (test_expect_failure) are "# TODO".
  notok=$CG_PCRE2_WORK/$t.not-ok
  sed -n '/# TODO/d; s/^not ok \([0-9]*\) - /\1 /p' "$log" > "$notok"
  while read -r num desc; do
    failed "$id.$num" "$desc"
  done < "$notok"
  n=$(wc -l < "$notok" | tr -d ' ')
  if [ "$rc" != 0 ] && [ "$n" = 0 ]; then
    tail -n 20 "$log"
    failed "$id" "the script exited $rc without a failing test"
  fi
  grep -q '^1\.\.[0-9]' "$log" || failed "$id" "the script did not finish"
done

if [ -z "$lib" ]; then
  echo "BASELINE failures: $(sort -u "$CG_PCRE2_FAILURES" | paste -sd ' ' -)"
  echo "SKIP baseline run on the system libpcre2-8 (failures above)"
  exit 77
fi
