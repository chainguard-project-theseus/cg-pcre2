#!/bin/sh
# scripts/target-dir.sh: print the absolute directory cargo builds into,
# for the scripts that read its output after a cargo build
# (scripts/link-so.sh, scripts/install.sh and the ci/ scripts that call
# them). Run from the repository root.
#
# It asks cargo (`cargo metadata --no-deps`'s target_directory), which
# follows every source cargo reads: CARGO_TARGET_DIR, CARGO_BUILD_TARGET_DIR
# and build.target-dir in any config file ($CARGO_HOME/config.toml, a
# .cargo/config.toml here or above). It exits 1, and its callers stop
# (they run under set -e), rather than guess, when:
#   - cargo is not on PATH, or `cargo metadata` fails or names no
#     directory: a guess of target/ may read an older build than the one
#     cargo just made elsewhere;
#   - the directory has a backslash or a double quote, which cargo's JSON
#     escapes and this does not decode (scripts/install.sh already limits
#     its paths to plain characters);
#   - CARGO_BUILD_TARGET is set, or a config file cargo reads sets
#     build.target: cargo then writes under DIR/TRIPLE/PROFILE, which no
#     caller reads. Cargo has no stable command to read config back, so
#     the files are scanned for the key (#1443): in each .cargo directory
#     from the physical working directory up (as cargo walks it), then
#     $CARGO_HOME (default $HOME/.cargo), the file
#     cargo reads there (the extensionless config when it exists, else
#     config.toml), for a bare or quoted key in [build], a dotted
#     build.target, or an inline build table; no awk, a scan that fails,
#     or a config that includes other files (cargo's include, which the
#     scan does not follow), is fatal. A --config on cargo's command line is not seen,
#     and these scripts pass none.
set -eu
die() { echo "target-dir.sh: $*" >&2; exit 1; }
[ -z "${CARGO_BUILD_TARGET:-}" ] ||
  die "CARGO_BUILD_TARGET=$CARGO_BUILD_TARGET puts cargo's output under a triple directory, which these scripts do not read; unset it"
# The config files cargo reads, as it finds them: .cargo/config.toml (or
# the older .cargo/config) here and in every directory above, then
# $CARGO_HOME's. Any of them setting build.target (a `target` key in
# [build], a dotted build.target, or an inline build table) is refused.
command -v awk > /dev/null 2>&1 || die "no awk to scan cargo's config files for build.target"
# check_config FILE: die if FILE sets build.target. Keys may be bare or
# quoted ("target", 'target'); a scan that cannot run is fatal too.
check_config() {
  [ -f "$1" ] || return 0
  _st=0
  LC_ALL=C awk -v sq="'" '
    BEGIN {
      s = "[ \t]*"; q = "[\"" sq "]?"
      b = q "build" q; t = q "target" q
      sect = "^" s "\\["; build_sect = "^" s "\\[" s b s "\\]"
      key = "^" s t s "="
      dotted = "^" s b s "\\." s t s "="
      inline = "^" s b s "=" s "\\{(.*[, \t])?" t s "="
      i = q "include" q
      incl_key = "^" s i s "="; incl_sect = "^" s "\\[\\[?" s i s "\\]"
    }
    $0 ~ incl_sect { incl = 1 }
    $0 ~ sect { inbuild = ($0 ~ build_sect); insect = 1; next }
    !insect && $0 ~ incl_key { incl = 1 }
    inbuild && $0 ~ key { found = 1 }
    $0 ~ dotted || $0 ~ inline { found = 1 }
    END { exit found ? 0 : (incl ? 3 : 1) }
  ' "$1" || _st=$?
  case $_st in
    0) die "$1 sets build.target, which puts cargo's output under a triple directory these scripts do not read; remove it" ;;
    1) ;;
    3) die "$1 includes other config files, which this scan does not follow (one could set build.target); inline them" ;;
    *) die "could not scan $1 for build.target (awk exited $_st)" ;;
  esac
}
# cargo_config DIR: the config file cargo reads in DIR: the extensionless
# config when it exists (cargo then ignores config.toml), else config.toml.
cargo_config() {
  if [ -f "$1/config" ]; then
    check_config "$1/config"
  else
    check_config "$1/config.toml"
  fi
}
# The physical directory, as cargo walks it (getcwd resolves symlinks).
d=$(pwd -P)
while :; do
  cargo_config "${d%/}/.cargo"
  [ -n "$d" ] && [ "$d" != / ] || break
  d=${d%/*}
done
cargo_config "${CARGO_HOME:-${HOME:-/root}/.cargo}"
command -v cargo > /dev/null 2>&1 ||
  die "no cargo on PATH to ask for its target directory; run where the build ran"
meta=$(cargo metadata --format-version 1 --no-deps --offline) ||
  die "cargo metadata failed, so cargo's target directory is unknown"
case $meta in
  *'"target_directory":"'*) ;;
  *) die "cargo metadata named no target_directory" ;;
esac
dir=${meta#*\"target_directory\":\"}
dir=${dir%%\"*}
case $dir in
  *\\*) die "cargo's target directory has a backslash or a double quote (JSON-escaped as '$dir'); use a plain path" ;;
  /*) ;;
  *) die "cargo metadata named a target directory that is not absolute: '$dir'" ;;
esac
printf '%s\n' "$dir"
