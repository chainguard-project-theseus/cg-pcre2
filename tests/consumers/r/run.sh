#!/bin/sh
# tests/consumers/r/run.sh: R's perl = TRUE regex tests on cg-pcre2 (README.md).
# Builds R from the release Wolfi ships, against Wolfi's pcre2-dev, then
# runs R's regex test scripts twice, once on the system libpcre2-8 and once
# on cg-pcre2's, and compares the two:
#
#   - utf8-regex.R and PCRE.R (R's `make check-devel` regexp tests) and
#     reg-tests-2.R (whose output R compares with reg-tests-2.Rout.save)
#     run whole; the id is the script name;
#   - reg-tests-1[a-e].R run through perl-parts.R, which reports each
#     top-level expression with a `perl` argument; the id is
#     <script>:<line>.
#
# An id fails when its cg-pcre2 run errs where the system run did not, or
# prints something else (R CMD Rdiff, which drops R's banner, after
# normalize below).
set -eu

version=4.6.2
sha256=c297040f6392b1dac6e5c0eb398422cfdaedf540ae2205edb9ad0d10cb10ee00
jobs=$(nproc 2> /dev/null || echo 4)
here=$(cd "$(dirname "$0")" && pwd)

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://cloud.r-project.org/src/base/R-${version%%.*}/R-$version.tar.gz" "$sha256")
tar -xzf "$tarball"
cd "R-$version"

# Wolfi's configure (R.yaml), minus what no regex test reaches: X11,
# cairo, the image libraries, Tcl/Tk, Java, ICU (collation) and readline.
# --with-pcre2 is configure's default made explicit: the build fails
# rather than fall back to TRE for perl = TRUE.
echo "configure R $version"
./configure --with-pcre2 --enable-R-shlib --disable-nls --disable-java \
  --without-recommended-packages --with-x=no --with-readline=no \
  --without-cairo --without-libpng --without-jpeglib --without-libtiff \
  --without-tcltk --without-ICU > ../configure.log 2>&1 ||
  { tail -n 40 ../configure.log; exit 1; }
echo "build R $version (-j$jobs)"
start=$(date +%s)
make -j"$jobs" > ../build.log 2>&1 || { tail -n 40 ../build.log; exit 1; }
echo "built in $(($(date +%s) - start))s"
readelf -d lib/libR.so | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  { echo "libR.so is not linked against libpcre2-8.so.0"; exit 1; }
R=$PWD/bin/R
tests=$PWD/tests

# The proof the harness requires: R (bin/R, a script that runs
# bin/exec/R with libR.so) initialized cg-pcre2's library. bin/R puts its
# own lib directory before LD_LIBRARY_PATH, and that holds no libpcre2-8.
sh "$CG_PCRE2_HARNESS" loaded "$R" --vanilla --no-echo -e 'grepl("a", "a", perl = TRUE)'
pcre=$(LD_LIBRARY_PATH=$CG_PCRE2_LIB "$R" --vanilla --no-echo -e 'cat(extSoftVersion()[["PCRE"]])')
echo "extSoftVersion()[[\"PCRE\"]]: $pcre"
case $pcre in
  *"(cg)"*) ;;
  *) echo "R does not report cg-pcre2's version"; exit 1 ;;
esac

# rrun NAME LIBDIR LOCALE R-ARG...: R as R's tests/Makefile runs it (R2,
# plus LC_ALL=LOCALE and LANGUAGE=en as its R does), in ../NAME.
mkdir -p "$CG_PCRE2_WORK/system" "$CG_PCRE2_WORK/cg-pcre2"
rrun() {
  d=$CG_PCRE2_WORK/$1 lib=$2 loc=$3
  shift 3
  (cd "$d" && LD_LIBRARY_PATH=$lib LC_ALL=$loc LANGUAGE=en SRCDIR=$tests \
    R_LIBS_USER=NULL R_DEFAULT_PACKAGES='' timeout 900 "$R" --vanilla "$@")
}

failed() {
  echo "not ok $1: $2"
  echo "$1" >> "$CG_PCRE2_FAILURES"
}

# normalize ROUT: ROUT.n without what may differ from run to run. PCRE.R
# prints libpcre2's version, to which cg-pcre2 adds " (cg)", and
# timings: the line after each `> st(...)` and "Time elapsed".
normalize() {
  sed 's/ (cg)//' "$1" |
    awk 'skip { skip = 0; next } /^> st\(/ { skip = 1 } !/^Time elapsed: / { print }' > "$1.n"
}

# Whole scripts. utf8-regex.R wants a UTF-8 (or Latin-1) locale and quits
# early without one, and R's check runs it and PCRE.R without LC_ALL=C.
for s in utf8-regex:C.UTF-8 PCRE:C.UTF-8 reg-tests-2:C; do
  name=${s%%:*} loc=${s#*:}
  for run in system cg-pcre2; do
    lib=
    [ "$run" = system ] || lib=$CG_PCRE2_LIB
    rc=0
    rrun "$run" "$lib" "$loc" < "$tests/$name.R" > "$CG_PCRE2_WORK/$run/$name.Rout" 2>&1 || rc=$?
    echo "$rc" > "$CG_PCRE2_WORK/$run/$name.rc"
    normalize "$CG_PCRE2_WORK/$run/$name.Rout"
  done
  src=$CG_PCRE2_WORK/system/$name sut=$CG_PCRE2_WORK/cg-pcre2/$name
  echo "== $name.R: exit $(cat "$src.rc") on the system libpcre2-8, $(cat "$sut.rc") on cg-pcre2"
  # The warning itself, not the echoed source that prints it.
  if grep -v '^[>+]' "$src.Rout" | grep -q 'this test must be done in a'; then
    echo "$name.R: no UTF-8 locale"
    exit 1
  fi
  if [ -f "$tests/$name.Rout.save" ]; then
    for run in system cg-pcre2; do
      if "$R" CMD Rdiff "$CG_PCRE2_WORK/$run/$name.Rout.n" "$tests/$name.Rout.save" 1 \
        > "$CG_PCRE2_WORK/$run/$name.save.diff" 2>&1; then
        echo "-- $name.Rout ($run) is $name.Rout.save"
      else
        echo "-- $name.Rout ($run) differs from $name.Rout.save:"
        head -n 20 "$CG_PCRE2_WORK/$run/$name.save.diff" | sed 's/^/  /'
      fi
    done
  fi
  if [ "$(cat "$sut.rc")" != 0 ] && [ "$(cat "$src.rc")" = 0 ]; then
    tail -n 20 "$sut.Rout" | sed 's/^/  /'
    failed "$name.R" "exit $(cat "$sut.rc") on cg-pcre2"
  elif ! "$R" CMD Rdiff "$src.Rout.n" "$sut.Rout.n" 1 > "$sut.diff" 2>&1; then
    head -n 40 "$sut.diff" | sed 's/^/  /'
    failed "$name.R" "prints something else on cg-pcre2"
  fi
done

# The perl = TRUE parts of reg-tests-1*.R, in the C locale as R runs them.
total=0
for f in "$tests"/reg-tests-1*.R; do
  name=${f##*/}
  for run in system cg-pcre2; do
    lib=
    [ "$run" = system ] || lib=$CG_PCRE2_LIB
    rrun "$run" "$lib" C --no-echo -f "$here/perl-parts.R" \
      --args "$f" "$CG_PCRE2_WORK/$run/$name.records" \
      > "$CG_PCRE2_WORK/$run/$name.log" 2>&1 || true
  done
  src=$CG_PCRE2_WORK/system/$name.records sut=$CG_PCRE2_WORK/cg-pcre2/$name.records
  grep -q '^END$' "$src" ||
    { tail -n 20 "$CG_PCRE2_WORK/system/$name.log"; echo "$name: did not finish on the system libpcre2-8"; exit 1; }
  n=$(grep -c '^[^E]' "$src" || true)
  total=$((total + n))
  echo "== $name: $n expressions with a perl argument"
  grep -q '^END$' "$sut" ||
    { tail -n 20 "$CG_PCRE2_WORK/cg-pcre2/$name.log" | sed 's/^/  /'; failed "$name" "did not finish on cg-pcre2"; }
  # id <TAB> status <TAB> output: an id whose record differs fails.
  awk -F '\t' 'NR == FNR { want[$1] = $0; next }
    $1 != "END" && want[$1] != $0 { print $1 }' "$src" "$sut" > "$CG_PCRE2_WORK/$name.differ"
  while read -r id; do
    echo "  system: $(grep -F "$id	" "$src" | cut -c1-300)"
    echo "  cg-pcre2:  $(grep -F "$id	" "$sut" | cut -c1-300)"
    failed "$id" "a perl = TRUE expression prints or errs differently on cg-pcre2"
  done < "$CG_PCRE2_WORK/$name.differ"
done
# R 4.6.2 has 21; a filter that found few would hide what it dropped.
[ "$total" -ge 15 ] || { echo "only $total expressions with a perl argument"; exit 1; }
echo "failures on cg-pcre2: $(sort -u "$CG_PCRE2_FAILURES" | sed '/^$/d' | wc -l | tr -d ' ')"
