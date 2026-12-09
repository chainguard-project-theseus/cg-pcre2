#!/bin/sh
# ci/melange.sh: build the draft Wolfi package definition with melange and
# check it (contrib/wolfi/cg-pcre2.yaml, design 5.4).
#
# contrib/wolfi/cg-pcre2.yaml defines six packages from one build:
# cg-pcre2-libpcre2-8-0, -16-0, -32-0, cg-pcre2-libpcre2-posix-3,
# cg-pcre2-dev and the empty cg-pcre2. This script builds them from this
# tree (`--build-option local-source`), runs the definition's test
# pipelines (melange test: ldd-check, the SONAMEs and version nodes,
# programs built with pkg-config's flags, pkg-config and pcre2-config
# versions), and then checks the APKs' provides and depends against what
# the definition promises:
#
#   cg-pcre2-libpcre2-8-0       provides so:libpcre2-8.so.0
#   cg-pcre2-libpcre2-16-0      provides so:libpcre2-16.so.0
#   cg-pcre2-libpcre2-32-0      provides so:libpcre2-32.so.0
#   cg-pcre2-libpcre2-posix-3   provides so:libpcre2-posix.so.3, depends on
#                               cg-pcre2-libpcre2-8-0=<version>
#   cg-pcre2-dev                depends on the four library packages
#                               =<version>
#   cg-pcre2                    depends on cg-pcre2-libpcre2-8-0=<version>
#
# Whether the library packages also provide Wolfi's names (libpcre2-8-0
# and so on) is TODO(#68) in the definition; this checks what it ships.
#
# It fails when there is no definition (a requested run must build
# something) and when a recipe it does not build sits beside it (any other
# *.yaml under contrib/wolfi/), so a draft never passes unbuilt. It builds a
# copy of the definition at a local epoch above any Wolfi publishes, so
# melange test cannot install a published cg-pcre2 in place of this build
# (below). It
# needs melange, bubblewrap (user namespaces), git and tar; the melange
# check's environment has them. The test/tw
# and test/pkgconf pipelines, and the build's strip and split/dev, are
# wolfi-dev/os's, fetched at WOLFI_OS_REV. The output goes outside the tree
# (MELANGE_OUT, default ${TMPDIR:-/tmp}/cg-pcre2-melange), since
# --source-dir copies the whole tree into the build.
set -eu

root=$(cd "$(dirname "$0")/.." && pwd)
recipe=$root/contrib/wolfi/cg-pcre2.yaml
out=${MELANGE_OUT:-${TMPDIR:-/tmp}/cg-pcre2-melange}
arch=$(uname -m)
# wolfi-dev/os at the commit whose pipelines/ this was checked against.
WOLFI_OS_REV=129c3a0be22d68cbbb6c996bebb3b7014f4d16be

echo "=== Melange: contrib/wolfi/cg-pcre2.yaml ==="
bad=0
for f in "$root"/contrib/wolfi/*.yaml "$root"/contrib/wolfi/*.yml; do
  [ -f "$f" ] || continue
  if [ "$f" != "$recipe" ]; then
    echo "FAIL melange: ${f#"$root"/} is a recipe ci/melange.sh does not build"
    bad=1
  fi
done
[ "$bad" -eq 0 ] || exit 1
if [ ! -f "$recipe" ]; then
  echo "FAIL melange: no package definition at contrib/wolfi/cg-pcre2.yaml to build"
  exit 1
fi
for tool in melange bwrap git tar; do
  if ! command -v "$tool" >/dev/null 2>&1; then
    echo "FAIL melange: $tool is not installed (apk add melange bubblewrap git)"
    exit 1
  fi
done
case $out in
  "$root" | "$root"/*)
    echo "FAIL melange: MELANGE_OUT ($out) is inside the tree, which --source-dir copies into the build"
    exit 1 ;;
esac
mkdir -p "$out"

os=$out/os
if [ "$(git -C "$os" rev-parse HEAD 2>/dev/null || true)" != "$WOLFI_OS_REV" ]; then
  rm -rf "$os"
  git init -q "$os"
  git -C "$os" sparse-checkout set pipelines
  git -C "$os" fetch -q --depth 1 --filter=blob:none https://github.com/wolfi-dev/os "$WOLFI_OS_REV"
  git -C "$os" checkout -q FETCH_HEAD
fi

[ -f "$out/melange.rsa" ] || melange keygen "$out/melange.rsa"
rm -rf "$out/packages"

# melange test installs each package under test, and the definition's test
# environments install cg-pcre2-dev, by bare name from both repositories,
# and the resolver takes the highest version. Once Wolfi publishes these
# names (#68), a published copy at a higher epoch would be tested in place
# of this build. So the build is of a copy of the definition whose epoch is
# LOCAL_EPOCH, above any Wolfi will reach, and the local repository is
# listed first. After the tests, every "installing NAME (VERSION)" line
# melange printed for the six names must name this build's version, so a
# published copy that still wins (a newer upstream version) fails the
# check rather than passing on Wolfi's packages. challoc's ci/melange.sh
# does the same.
LOCAL_EPOCH=999999
names="cg-pcre2 cg-pcre2-libpcre2-8-0 cg-pcre2-libpcre2-16-0 cg-pcre2-libpcre2-32-0 cg-pcre2-libpcre2-posix-3 cg-pcre2-dev"
version=$(sed -n 's/^  version: "\(.*\)"$/\1/p' "$recipe" | head -n 1)
full=$version-r$LOCAL_EPOCH
build_recipe=$out/cg-pcre2.yaml
sed 's/^  epoch: [0-9]*$/  epoch: '"$LOCAL_EPOCH"'/' "$recipe" >"$build_recipe"
if ! grep -qx "  epoch: $LOCAL_EPOCH" "$build_recipe"; then
  echo "FAIL melange: no '  epoch: N' line in contrib/wolfi/cg-pcre2.yaml to replace"
  exit 1
fi

# The build fetches crates. Where the host reaches crates.io through a
# TLS-intercepting egress proxy (a CI check's guest, say),
# the build environment's own ca-certificates-bundle does not trust it,
# so cargo gets the host's bundle through melange's cache directory
# (mounted at /var/cache/melange).
mkdir -p "$out/cache"
host_ca=/etc/ssl/certs/ca-certificates.crt
: >"$out/build.env"
if [ -f "$host_ca" ]; then
  cp "$host_ca" "$out/cache/host-ca.crt"
  echo "CARGO_HTTP_CAINFO=/var/cache/melange/host-ca.crt" >"$out/build.env"
fi

echo "=== melange build ==="
melange build "$build_recipe" --arch "$arch" \
  --source-dir "$root" --build-option local-source \
  --cache-dir "$out/cache" --env-file "$out/build.env" \
  --pipeline-dir "$os/pipelines" \
  --repository-append https://packages.wolfi.dev/os \
  --keyring-append https://packages.wolfi.dev/os/wolfi-signing.rsa.pub \
  --signing-key "$out/melange.rsa" --out-dir "$out/packages" --runner bubblewrap

echo "=== melange test ==="
rc=0
melange test "$build_recipe" --arch "$arch" \
  --pipeline-dirs "$os/pipelines" \
  --repository-append "$out/packages" --keyring-append "$out/melange.rsa.pub" \
  --repository-append https://packages.wolfi.dev/os \
  --keyring-append https://packages.wolfi.dev/os/wolfi-signing.rsa.pub \
  --runner bubblewrap >"$out/test.log" 2>&1 || rc=$?
cat "$out/test.log"
[ "$rc" -eq 0 ] || { echo "FAIL melange: melange test exited $rc"; exit 1; }

echo "=== The tests ran on this build ==="
# A name no test environment installs (the empty cg-pcre2 has no tests)
# is listed; at least one must be installed.
tested=0
for n in $names; do
  installed=$(sed -n "s/.* INFO installing $n (\([^)]*\))\$/\1/p" "$out/test.log" | sort -u)
  if [ -z "$installed" ]; then
    echo "note: no test environment installs $n"
    continue
  fi
  tested=1
  if [ "$installed" != "$full" ]; then
    echo "FAIL melange: melange test installed $n $(printf '%s' "$installed" | tr '\n' ' '), not this build's $full"
    bad=1
  else
    echo "PASS $n: every test environment installed $full"
  fi
done
if [ "$tested" -eq 0 ]; then
  echo "FAIL melange: melange test installed none of the six packages"
  bad=1
fi
[ "$bad" -eq 0 ] || exit 1

echo "=== Provides and depends ==="
# pkginfo NAME: the .PKGINFO of NAME's APK.
pkginfo() {
  apk_file=$out/packages/$arch/$1-$full.apk
  [ -f "$apk_file" ] || { echo "FAIL melange: no $1-$full.apk in $out/packages/$arch"; return 1; }
  # tar warns about the APK-TOOLS.checksum.* extended headers it skips.
  tar -xzOf "$apk_file" .PKGINFO 2>/dev/null
}
# has NAME LINE: NAME's .PKGINFO has a line that starts with LINE.
has() {
  if pkginfo "$1" | grep -q -- "^$2"; then
    echo "PASS $1: $2"
  else
    echo "FAIL $1: no '$2' in .PKGINFO"
    bad=1
  fi
}
for w in 8 16 32; do
  has "cg-pcre2-libpcre2-$w-0" "provides = so:libpcre2-$w.so.0="
done
has cg-pcre2-libpcre2-posix-3 "provides = so:libpcre2-posix.so.3="
has cg-pcre2-libpcre2-posix-3 "depend = cg-pcre2-libpcre2-8-0=$full"
for p in cg-pcre2-libpcre2-8-0 cg-pcre2-libpcre2-16-0 cg-pcre2-libpcre2-32-0 cg-pcre2-libpcre2-posix-3; do
  has cg-pcre2-dev "depend = $p=$full"
done
has cg-pcre2 "depend = cg-pcre2-libpcre2-8-0=$full"
[ "$bad" -eq 0 ] || exit 1
echo "PASS melange: the six packages build, pass their tests and carry their provides and depends"
