#!/bin/sh
# ci/lint-unsafe.sh: every crate except cg-pcre2-capi forbids unsafe code at
# its root (design 6, rule 1): `#![forbid(unsafe_code)]`, or, in a crate
# Verus verifies, `#![cfg_attr(not(verus_keep_ghost), forbid(unsafe_code))]`,
# which forbids it in every ordinary build and only denies it while Verus
# runs (its `assume_specification` contracts expand to `unsafe` items,
# which ordinary builds erase; verus/README.md). cg-pcre2-capi is the one
# crate allowed `unsafe`; clippy's undocumented_unsafe_blocks (workspace
# lints) makes each of its blocks carry a SAFETY: comment.
set -eu
fail=0
for root in crates/*/src/lib.rs; do
  case $root in crates/cg-pcre2-capi/*) continue ;; esac
  if grep -q -e '^#!\[forbid(unsafe_code)\]' \
    -e '^#!\[cfg_attr(not(verus_keep_ghost), forbid(unsafe_code))\]' "$root"; then
    echo "ok   $root"
  else
    echo "FAIL $root lacks #![forbid(unsafe_code)]"; fail=1
  fi
done

# A ghost token minted with `Tracked::assume_new` stands for a premise (the
# C caller's contract for a buffer or object argument, an allocator's), so
# it may appear only in the trusted wrappers that state that premise as a
# seam. Anywhere else, unverified code could mint a token and skip the
# contract, with no `unsafe` block to flag it. A C caller's argument token
# is minted in one place, the generic `c_mint`; each kind's mint
# (`c_buffer`, `c_object`, ...) is verified over it and states the C
# caller's contract as its `# Safety`. Which kinds `c_mint` makes, and
# which functions call it, the kit counter holds to verus/MINTS: it reads the
# syntax tree, so aliases and layout do not hide them.
allowed='
crates/cg-pcre2-capi/src/object.rs c_mint
crates/cg-pcre2-capi/src/object.rs kill
crates/cg-pcre2-capi/src/object.rs malloc_block
crates/cg-pcre2-capi/src/object.rs c_malloc
crates/cg-pcre2-capi/src/code.rs kill_code
crates/cg-pcre2-capi/src/exec.rs pages_new
crates/cg-pcre2-capi/src/exec.rs pages_exec
'
# Each line is a file and the fn in it that mints a token. The pattern is
# the bare `assume_new`, as the kit counter's is, so a turbofish
# (`Tracked::<T>::assume_new`) or an alias of `Tracked` is caught too.
# The $ signs are awk's, not the shell's.
# shellcheck disable=SC2016
mints='
  FNR == 1 { name = "" }
  /^[[:space:]]*\/\// { next }
  match($0, /fn [A-Za-z_][A-Za-z0-9_]*/) { name = substr($0, RSTART + 3, RLENGTH - 3) }
  /assume_new/ { print FILENAME, name }
'
# Self-test: the plain, turbofish and alias forms are each found.
probe=$(awk "$mints" <<'PROBE'
fn plain() { let t: Tracked<u8> = Tracked::assume_new(); }
fn turbofish() { let t = Tracked::<CBuf<u8>>::assume_new(); }
type K = Tracked<u8>;
fn alias() { let t = K::assume_new(); }
PROBE
)
if [ "$(printf '%s\n' "$probe" | awk '{print $NF}' | tr '\n' ' ')" != "plain turbofish alias " ]; then
  echo "FAIL the assume_new pattern misses a probe form: $probe"; fail=1
fi
sites=$(find crates -path '*/target' -prune -o -name '*.rs' -exec awk "$mints" {} +)
while read -r f site; do
  [ -n "$f" ] || continue
  if printf '%s\n' "$allowed" | grep -qx "$f $site"; then
    echo "ok   $f $site mints a token (a seam)"
  else
    echo "FAIL $f $site calls assume_new outside a token seam"; fail=1
  fi
done <<SITES
$sites
SITES
exit $fail
