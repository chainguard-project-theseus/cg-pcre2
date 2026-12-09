#!/bin/sh
# shellcheck disable=SC2086 # the package lists are lists of words
# tests/packaging/swap.sh REPO: install Wolfi's pcre2, swap it for
# cg-pcre2, then roll back, running the same consumers at each step
# (design 5.4, release-readiness gate 14).
#
# REPO is the APK repository ci/melange.sh writes ($MELANGE_OUT/packages,
# with <arch>/APKINDEX.tar.gz), and REPO/../melange.rsa.pub its key.
# It changes the system's packages, so it runs as root in a throwaway
# Wolfi container:
#
#   docker run --rm -v "$MELANGE_OUT:/m:ro" -v "$PWD/tests:/t:ro" \
#     cgr.dev/chainguard/wolfi-base sh /t/packaging/swap.sh /m/packages
#
# The steps, each of which fails the test when it does not hold:
#
#   1. cg-pcre2 is the preferred provider of the libraries (its
#      provider-priority): on this fresh system, with both repositories,
#      apk would install the consumers on cg-pcre2's four library
#      packages and no Wolfi one. The pkg-config and pcre2-config names
#      still resolve to Wolfi's pcre2-dev, whose 10.49-rN outranks
#      cg-pcre2-dev's 10.49, and it brings Wolfi's libraries. A system
#      installed before cg-pcre2's repository was added keeps Wolfi's
#      five packages through `apk upgrade`.
#   2. Consumers run on Wolfi's libraries: grep -P, git grep -P and
#      Wolfi's pcre2grep (8 bits), fish's `string` (32 bits), wide.c built
#      here against Wolfi's pcre2-dev (16 and 32 bits and the POSIX
#      wrapper), pkg-config and pcre2-config. Their output is the
#      reference.
#   3. `apk add` of the five cg-pcre2 packages replaces Wolfi's five in one
#      transaction. No Wolfi pcre2 library is left, every pcre2 file on
#      the system belongs to a cg-pcre2 package, and the file lists match
#      Wolfi's except for the static archives cg-pcre2 does not ship (#1621; each
#      package's own SBOM under /var/lib/db/sbom is left out).
#   4. The same consumers, the same wide.c binary included, give the same
#      output on cg-pcre2, and the version lines name cg-pcre2. `apk upgrade` keeps cg-pcre2.
#   5. `apk del` of the five cg-pcre2 packages brings Wolfi's back. The
#      pcre2 files are byte for byte the ones of step 2, and the consumers'
#      output, version lines included, is step 2's again.
#   6. The same without pcre2-dev, whose exact-version dependencies pin
#      Wolfi's libraries in steps 1 to 5: with only the library
#      consumers left, `apk upgrade` keeps Wolfi's four libraries, `apk
#      add` of cg-pcre2's four swaps them, `apk del` brings Wolfi's back,
#      and grep -V and pcre2grep -V print what they printed in step 2.
set -eu

[ $# -eq 1 ] || { echo "usage: $0 REPO" >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$1" && pwd)
key=$(dirname "$repo")/melange.rsa.pub
[ -f "$repo/$(uname -m)/APKINDEX.tar.gz" ] ||
  { echo "swap: no $(uname -m)/APKINDEX.tar.gz under $repo" >&2; exit 2; }
[ -f "$key" ] || { echo "swap: no key at $key" >&2; exit 2; }
[ "$(id -u)" = 0 ] || { echo "swap: run as root in a throwaway container" >&2; exit 2; }

work=$(mktemp -d)
bad=0
fail() { echo "FAIL $*"; bad=1; }
pass() { echo "PASS $*"; }
# expect GOT WANT PASS-TEXT FAIL-TEXT
expect() { if [ "$1" = "$2" ]; then pass "$3"; else fail "$4"; fi; }

wolfi_pkgs="libpcre2-8-0 libpcre2-16-0 libpcre2-32-0 libpcre2-posix-3 pcre2-dev"
cg_pkgs="cg-pcre2-libpcre2-8-0 cg-pcre2-libpcre2-16-0 cg-pcre2-libpcre2-32-0 cg-pcre2-libpcre2-posix-3 cg-pcre2-dev"
# The consumers: prebuilt Wolfi packages that load the four libraries.
consumers="grep git pcre2 fish pkgconf build-base"
# Those of them that depend on the libraries.
lib_consumers="grep git pcre2 fish"
dev_names="pc:libpcre2-8 pc:libpcre2-16 pc:libpcre2-32 pc:libpcre2-posix cmd:pcre2-config"

cp "$key" /etc/apk/keys/
# A guest built from a package list may have no repositories file.
grep -qs 'packages.wolfi.dev/os' /etc/apk/repositories ||
  echo https://packages.wolfi.dev/os >> /etc/apk/repositories
apk update -q

# pcre2_files: every file and link of the pcre2 libraries, headers,
# pkg-config files and pcre2-config on the system, with a checksum.
pcre2_files() {
  find /usr/lib /usr/include /usr/bin -maxdepth 2 \
    \( -name 'libpcre2-*' -o -name 'pcre2*.h' -o -name 'pcre2-config' \) |
    sort | while read -r f; do
      if [ -L "$f" ]; then
        echo "$f -> $(readlink "$f")"
      else
        echo "$f $(sha256sum "$f" | cut -d' ' -f1)"
      fi
    done
}

# installed NAME...: those of the names that are installed packages (apk
# info -e also answers for a name another package provides).
installed() {
  apk info -q | sort -u > "$work/pkgs"
  for p in "$@"; do grep -x "$p" "$work/pkgs" || true; done
}

# planned NAME... -- ARG...: those of the names `apk add -s ARG...`
# would install on an empty root (so this system's own packages do not
# sway apk), with cg-pcre2's repository listed after Wolfi's. apk
# prefers the earlier repository when nothing else decides, so only the
# provider-priority makes it pick cg-pcre2.
planned() {
  : > "$work/names"
  while [ "$1" != -- ]; do echo "$1" >> "$work/names"; shift; done
  shift
  { cat /etc/apk/repositories; echo "$repo"; } > "$work/repos"
  set -- --root "$work/root" --keys-dir /etc/apk/keys \
    --repositories-file "$work/repos" "$@"
  if [ ! -d "$work/root" ]; then
    mkdir -p "$work/root"
    apk add -q --initdb --root "$work/root" --keys-dir /etc/apk/keys
    apk update -q --root "$work/root" --keys-dir /etc/apk/keys \
      --repositories-file "$work/repos"
  fi
  apk add -s "$@" > "$work/plan" 2>&1 ||
    { cat "$work/plan"; fail "apk add -s $*"; }
  sed -n 's/^([0-9]*\/[0-9]*) Installing \([^ ]*\) .*/\1/p' "$work/plan" |
    sort -u > "$work/planned"
  while read -r p; do grep -x "$p" "$work/planned" || true; done < "$work/names"
}

# file_list PKG...: the files the packages own, one per line, sorted.
file_list() {
  for p in "$@"; do apk info -qL "$p"; done |
    sed -e '/^$/d' -e '\|^var/lib/db/sbom/|d' | sort
}

# run_consumers OUT: the consumers' output, minus the version lines,
# into OUT; the version lines into OUT.version.
run_consumers() {
  out=$1
  d=$work/run
  rm -rf "$d"; mkdir -p "$d"
  {
    printf 'alpha 12-34\nBeta 5-6\nnaïve café\nfoofoo bar\n' > "$d/in.txt"
    echo "== grep -P"
    grep -P '\d+-\d+' "$d/in.txt"
    grep -oP '(?<=\s)\d+' "$d/in.txt"
    grep -P '(\w+)\1' "$d/in.txt"
    grep -cP '(?i)beta|ALPHA' "$d/in.txt"
    grep -P '\p{L}+é' "$d/in.txt"
    grep -wP 'ca\S+' "$d/in.txt"
    grep -P '(' "$d/in.txt" 2>&1 || echo "exit $?"
    echo "== git grep -P"
    git init -q "$d/repo"
    cp "$d/in.txt" "$d/repo/in.txt"
    git -C "$d/repo" add in.txt
    git -C "$d/repo" grep -P -n '(?<=a)\w{3}'
    git -C "$d/repo" grep -P -c '\bfoo(?=foo)'
    echo "== pcre2grep"
    pcre2grep -o '(\d)(?=-)' "$d/in.txt"
    pcre2grep -u '\x{e9}' "$d/in.txt"
    echo "== fish string"
    # shellcheck disable=SC2016 # fish expands $status
    fish -c 'string match -r "(\d+)-(\d+)" "alpha 12-34"
      string replace -ar "(?i)[aeiou]" _ "Naïve Café"
      string match -qr "^\p{Lu}" "Été"; echo $status'
    echo "== wide.c"
    "$work/wide"
    echo "== pkg-config"
    for m in libpcre2-8 libpcre2-16 libpcre2-32 libpcre2-posix; do
      echo "$m $(pkg-config --modversion $m) $(pkg-config --cflags --libs $m)"
    done
    echo "== pcre2-config"
    for o in --version --prefix --cflags --cflags-posix --libs8 --libs16 --libs32 --libs-posix; do
      echo "$o $(pcre2-config $o)"
    done
  } > "$out" 2>&1
  {
    grep -V | grep PCRE2
    pcre2grep -V
  } > "$out.version" 2>&1
}

echo "=== 1. Which pcre2 apk picks"
# Only virtual names: apk chooses the providers, and the libraries come
# in as the consumers' dependencies.
cg_libs="cg-pcre2-libpcre2-8-0 cg-pcre2-libpcre2-16-0 cg-pcre2-libpcre2-32-0 cg-pcre2-libpcre2-posix-3"
got=$(planned $cg_pkgs $wolfi_pkgs -- $lib_consumers | paste -sd ' ' -)
expect "$got" "$cg_libs" "the consumers would get $got" \
  "the consumers would get '$got', not cg-pcre2's libraries alone"
got=$(planned $cg_pkgs $wolfi_pkgs -- $dev_names | paste -sd ' ' -)
expect "$got" "$wolfi_pkgs" "the pkg-config and pcre2-config names would get $got" \
  "the pkg-config and pcre2-config names would get '$got', not Wolfi's five"
# A system from before cg-pcre2's repository: Wolfi's pcre2, which
# apk upgrade keeps once the repository is added.
apk add -q $consumers $dev_names
echo "$repo" >> /etc/apk/repositories
apk update -q
apk upgrade -q
got=$(installed $wolfi_pkgs | paste -sd ' ' -)
expect "$got" "$wolfi_pkgs" "installed: $got" "installed Wolfi packages: $got"
got=$(installed $cg_pkgs | paste -sd ' ' -)
expect "$got" "" "apk upgrade keeps Wolfi's pcre2" "apk upgrade installed cg-pcre2: $got"

echo "=== 2. The consumers on Wolfi's pcre2"
# shellcheck disable=SC2046 # pkg-config's flags are words
cc -o "$work/wide" "$here/wide.c" $(pkg-config --cflags --libs libpcre2-16 libpcre2-32 libpcre2-posix)
pcre2_files > "$work/files.wolfi"
file_list $wolfi_pkgs > "$work/list.wolfi"
run_consumers "$work/out.wolfi"
sed 's/^/  /' "$work/out.wolfi.version"
if grep -q '(cg)' "$work/out.wolfi.version"; then
  fail "a version line names cg-pcre2 before the swap"
else
  pass "the version lines name PCRE2 alone"
fi

echo "=== 3. Swap: apk add $cg_pkgs"
apk add $cg_pkgs
got=$(installed $wolfi_pkgs | paste -sd ' ' -)
expect "$got" "" "Wolfi's five packages are gone" "still installed: $got"
got=$(installed $cg_pkgs | paste -sd ' ' -)
expect "$got" "$cg_pkgs" "installed: $got" "installed cg-pcre2 packages: $got"
# Every pcre2 file belongs to an installed cg-pcre2 package.
pcre2_files | cut -d' ' -f1 | while read -r f; do
  owner=$(apk info -qW "$f" 2>/dev/null | sed 's/-[^-]*-r[0-9]*$//')
  case " $cg_pkgs " in
    *" $owner "*) ;;
    *) echo "FAIL $f is owned by '${owner:-nothing}'" ;;
  esac
done > "$work/owners"
if [ -s "$work/owners" ]; then cat "$work/owners"; bad=1; else pass "every pcre2 file belongs to cg-pcre2"; fi
# The file lists: Wolfi's, without its static archives.
file_list $cg_pkgs > "$work/list.cg"
grep -v '\.a$' "$work/list.wolfi" > "$work/list.wolfi.shared"
if diff -u "$work/list.wolfi.shared" "$work/list.cg"; then
  pass "cg-pcre2's files are Wolfi's, less $(grep -c '\.a$' "$work/list.wolfi") static archives"
else
  fail "the file lists differ (above)"
fi

echo "=== 4. The consumers on cg-pcre2"
run_consumers "$work/out.cg"
sed 's/^/  | /' "$work/out.cg"
sed 's/^/  /' "$work/out.cg.version"
n=$(grep -c '(cg)' "$work/out.cg.version" || true)
expect "$n" 2 "grep -V and pcre2grep -V name cg-pcre2" "$n of 2 version lines name cg-pcre2"
if diff -u "$work/out.wolfi" "$work/out.cg"; then
  pass "the consumers' output is the same ($(wc -l < "$work/out.cg") lines)"
else
  fail "the consumers' output differs (above)"
fi
apk upgrade -q
got=$(installed $cg_pkgs | paste -sd ' ' -)
expect "$got" "$cg_pkgs" "apk upgrade keeps cg-pcre2" "after apk upgrade: $got"

echo "=== 5. Roll back: apk del $cg_pkgs"
apk del $cg_pkgs
got=$(installed $wolfi_pkgs | paste -sd ' ' -)
expect "$got" "$wolfi_pkgs" "back: $got" "after rollback, installed: $got"
got=$(installed $cg_pkgs | paste -sd ' ' -)
expect "$got" "" "no cg-pcre2 package left" "still installed: $got"
pcre2_files > "$work/files.back"
if diff -u "$work/files.wolfi" "$work/files.back"; then
  pass "the pcre2 files are byte for byte the ones before the swap"
else
  fail "the pcre2 files differ from before the swap (above)"
fi
run_consumers "$work/out.back"
if diff -u "$work/out.wolfi" "$work/out.back" &&
   diff -u "$work/out.wolfi.version" "$work/out.back.version"; then
  pass "the consumers' output, version lines included, is the same as before the swap"
else
  fail "the consumers' output differs from before the swap (above)"
fi

echo "=== 6. Without pcre2-dev"
wolfi_libs="libpcre2-8-0 libpcre2-16-0 libpcre2-32-0 libpcre2-posix-3"
apk del -q $dev_names pkgconf build-base
got=$(installed $wolfi_pkgs $cg_pkgs | paste -sd ' ' -)
expect "$got" "$wolfi_libs" "left: $got" "left after removing pcre2-dev: $got"
apk upgrade -q
got=$(installed $wolfi_pkgs $cg_pkgs | paste -sd ' ' -)
expect "$got" "$wolfi_libs" "apk upgrade keeps Wolfi's libraries" "after apk upgrade: $got"
apk add -q $cg_libs
got=$(installed $wolfi_pkgs $cg_pkgs | paste -sd ' ' -)
expect "$got" "$cg_libs" "apk add swaps in $got" "after apk add: $got"
apk del -q $cg_libs
got=$(installed $wolfi_pkgs $cg_pkgs | paste -sd ' ' -)
expect "$got" "$wolfi_libs" "apk del brings back $got" "after apk del: $got"
# The consumers' version lines name PCRE2 alone again.
{ grep -V | grep PCRE2; pcre2grep -V; } > "$work/out.libs.version" 2>&1
if diff -u "$work/out.wolfi.version" "$work/out.libs.version"; then
  pass "grep -V and pcre2grep -V are as before the swap"
else
  fail "the version lines differ from before the swap (above)"
fi

rm -rf "$work"
if [ "$bad" -ne 0 ]; then
  echo "FAIL swap"
  exit 1
fi
echo "PASS swap: cg-pcre2 replaces Wolfi's pcre2 and rolls back cleanly"
