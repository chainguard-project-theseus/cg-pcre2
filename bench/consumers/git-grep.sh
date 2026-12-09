#!/bin/sh
# bench/consumers/git-grep.sh: Wolfi's git grep -P over the Linux 6.12
# source tree (fetched by URL and SHA-256, unpacked once into $CB_WORK),
# one case per line of git-grep/patterns.txt, each in the C locale and in
# C.UTF-8: `git grep --no-index -P -c PATTERN`, with git's default
# threads and again with 4 (the -t4 cases). Run by run.sh (README.md);
# lib.sh does the measuring.
#
# Why -t4: git grep's main thread hands each file to its workers through
# one locked queue. With more workers than it can feed (16 by default on
# a 16-vCPU VM, and still at 8) the workers wait, and waking them sets
# git's time, not the library's: a faster library leaves them idle more
# often, so git grep gets slower (#1342). At 4 threads git grep is still
# limited by its matching. The default-thread cases stay, as Wolfi users
# run git grep that way.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"

version=6.12
sha256=b1a2562be56e42afb3f8489d4c2a7ac472ac23098f1ef1c1e40da601f54625eb

git=/usr/bin/git
readelf -d "$git" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  die "git-grep: $git is not linked against libpcre2-8.so.0"

tree=$CB_WORK/linux-$version
if [ ! -f "$tree/.unpacked" ]; then
  tarball=$(fetch "https://cdn.kernel.org/pub/linux/kernel/v6.x/linux-$version.tar.xz" "$sha256")
  echo "git-grep: unpacking linux-$version"
  rm -rf "$tree"
  xz -dc "$tarball" | tar -xf - -C "$CB_WORK"
  [ -f "$tree/Makefile" ] || die "git-grep: $tarball did not unpack to $tree"
  touch "$tree/.unpacked"
fi
cd "$tree"
prove "$git" grep --no-index -P 'x' -- Makefile
echo "git-grep: $tree, $(find . -type f | wc -l | tr -d ' ') files, $(git --version)"

tab=$(printf '\t')
sed -e '/^#/d' -e '/^$/d' "$CB_DIR/git-grep/patterns.txt" |
  while IFS=$tab read -r name pattern; do
    for loc in C C.UTF-8; do
      case $loc in C) c=$name ;; *) c=$name-utf8 ;; esac
      measure git-grep "$c" env LC_ALL=$loc "$git" grep --no-index -P -c -- "$pattern"
      measure git-grep "$c-t4" env LC_ALL=$loc "$git" grep --no-index --threads=4 -P -c -- "$pattern"
    done
  done
