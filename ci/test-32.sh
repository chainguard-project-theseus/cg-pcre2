#!/bin/sh
# ci/test-32.sh: the safe crates' tests on a 32-bit target (the test / test32
# check; design 6 rule 6). A usize product or a u32-to-usize conversion that
# overflows only where usize is 32 bits never trips on the 64-bit hosts the
# other checks run on.
#
# Wolfi's rust ships only the host's standard library, so this installs the
# official toolchain with rustup under target/test32 and builds with it alone
# (Wolfi's std and rustup's cannot be mixed). Pins, each checked before use:
# rustup-init by version and SHA-256, and the toolchain by version and the
# SHA-256 of its channel manifest. rustup checks every component it installs
# against that manifest's hashes, and this script checks that the manifest
# rustup installed from lists only hashes the pinned manifest lists.
#
# The target is i686-unknown-linux-musl (design 6 rule 6 has the comparison
# with wasm32-wasip1): static and self-contained, it needs no 32-bit libc,
# runs natively on an x86_64 kernel (the check's medium-amd64) and under
# qemu-user on aarch64, and unwinds, so
# threads and #[should_panic] behave as on the 64-bit hosts.
set -eu

toolchain=1.99.1
# sha256 of https://static.rust-lang.org/dist/channel-rust-1.99.1.toml
manifest_sum=fb152be80975c194aa5fc684b2aec3a6e14e2b855efe2faa4e5f8ae6e590f463
target=i686-unknown-linux-musl

# shellcheck source=ci/lib.sh
. "$(dirname "$0")/lib.sh"
host=$(rust_host test-32)

# i686 binaries run natively on an x86_64 kernel and under qemu-user
# elsewhere.
top=$(pwd)
runner=
[ "$host" = x86_64-unknown-linux-gnu ] || runner=qemu-i386

# The check's environment has curl and the runner; any other host
# installs what it lacks, as ci/corpora.sh does.
missing=
command -v curl >/dev/null 2>&1 || missing=curl
if [ -n "$runner" ] && ! command -v "$runner" >/dev/null 2>&1; then missing="$missing qemu-user"; fi
if [ -n "$missing" ]; then
  if ! command -v apk >/dev/null 2>&1 || [ "$(id -u)" != 0 ]; then
    echo "test-32: missing$missing (and no apk as root to install it)" >&2
    exit 1
  fi
  echo "apk add $missing"
  # shellcheck disable=SC2086 # one word per package
  apk add -q --no-cache $missing >/dev/null
fi

home=$top/target/test32
export RUSTUP_HOME="$home/rustup" CARGO_HOME="$home/cargo"
export CARGO_TARGET_DIR="$home/target" RUSTUP_INIT_SKIP_PATH_CHECK=yes
export PATH="$CARGO_HOME/bin:$PATH"
mkdir -p "$home"
start=$(date +%s)

rustup_pinned test-32 "$home" "https://static.rust-lang.org/dist/channel-rust-$toolchain.toml" \
  "$manifest_sum" "$toolchain" --target "$target"

# Static and self-contained: musl's crt and libc come with the target's std,
# and rust-lld (in the rustc component) links them, so no 32-bit C toolchain
# is needed.
export CARGO_TARGET_I686_UNKNOWN_LINUX_MUSL_LINKER=rust-lld
[ -z "$runner" ] || export CARGO_TARGET_I686_UNKNOWN_LINUX_MUSL_RUNNER="$runner"

# CG_PCRE2_TEST32_SHARD splits the run in three for the three checks
# (#1516), with a name filter on the same build: `native` runs the tests
# whose names hold linear::native::, `linear` the other tests whose names
# hold linear::, `rest` every test whose name does not hold linear::, so
# each libtest test runs in exactly one (cg-pcre2-testdata's `upstream`
# test is harness = false, ignores the filter and runs in all three); unset
# or `all` runs every test, as before.
shard=${CG_PCRE2_TEST32_SHARD:-all}
set -- -p cg-pcre2-syntax -p cg-pcre2-unicode -p cg-pcre2 -p cg-pcre2-testdata
case $shard in
  all) ;;
  native) set -- "$@" -- linear::native:: ;;
  linear) set -- "$@" -- linear:: --skip linear::native:: ;;
  rest) set -- "$@" -- --skip linear:: ;;
  *) echo "test-32: CG_PCRE2_TEST32_SHARD is '$shard', not all, native, linear or rest" >&2; exit 1 ;;
esac
cargo test --locked --no-fail-fast --target "$target" "$@"
echo "test-32: $target ($shard) passed in $(($(date +%s) - start))s"
