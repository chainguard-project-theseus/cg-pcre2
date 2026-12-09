#!/bin/sh
# ci/conformance-latest.sh: PCRE2 10.49's testdata against the newest
# libpcre2 Wolfi ships.
#
# The testdata and its expected outputs describe PCRE2 10.49. This script,
# run on a schedule (the conformance-latest check), upgrades Wolfi's
# pcre2-dev and its libraries (libpcre2-8, -16, -32 and -posix) to the
# newest release Wolfi ships and runs the testdata against that reference
# itself (ci/conformance.sh testdata with CONFORMANCE_TARGET=reference),
# where every block must pass. A block it fails is behaviour a newer
# upstream release, or a new -rN, changed, and it shows up before the port
# moves to that release. Running cg-pcre2 again would not show it: the
# port and the tests are the same as on the pull request. It is advisory:
# red means read the log, not that main is broken.
set -eu

pkgs="pcre2-dev libpcre2-8-0 libpcre2-16-0 libpcre2-32-0 libpcre2-posix-3"
# Wolfi's own repository, named here: a check guest's repositories file may
# name a host it cannot reach (ci/consumers.sh), and with an index it cannot
# fetch, `apk add --upgrade` of packages already installed exits 0 having
# upgraded nothing (apk-tools 2.14), so the run would pass against the
# release the environment was built with. `apk update` exits non-zero when
# the index cannot be fetched, so the refresh is checked first.
wolfi="--repositories-file /dev/null --repository https://packages.wolfi.dev/os"

echo "=== Refreshing Wolfi's index ==="
# shellcheck disable=SC2086 # wolfi is a list of apk options
if ! apk update $wolfi; then
  echo "FAIL conformance-latest: could not fetch Wolfi's index from https://packages.wolfi.dev/os, so the newest release is unknown"
  exit 1
fi
echo "=== Upgrading $pkgs to the newest Wolfi ships ==="
# shellcheck disable=SC2086 # pkgs is a list of package names
apk add --upgrade $wolfi $pkgs
# shellcheck disable=SC2086
apk list -I $pkgs

CONFORMANCE_TARGET=reference exec sh ci/conformance.sh testdata
