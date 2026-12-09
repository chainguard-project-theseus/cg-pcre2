# shellcheck shell=sh
# ci/lib.sh: helpers shared by the ci/ scripts. Sourced, not run: a script
# loads it from its own directory with
#
#   # shellcheck source=ci/lib.sh
#   . "$(dirname "$0")/lib.sh"
#
# and keeps its own pins and invocations. Defines functions only.

# fetch URL SHA256 FILE: download URL to FILE and check its SHA-256. Any
# curl error is retried (the egress path sometimes answers one request
# with a bad status, such as HTTP 618; #2012), and a FILE whose SHA-256
# does not match is removed before fetch fails. FETCH_PROTO (default
# `=https`, which refuses a redirect off https) is curl's --proto list;
# only `ci/shellcheck.sh --self-test` sets it, for its local server.
fetch() {
  curl -sSfL --proto "${FETCH_PROTO:-=https}" --connect-timeout 30 \
    --retry 5 --retry-delay 5 --retry-all-errors -o "$3" "$1" || return 1
  echo "$2  $3" | sha256sum -c - || { rm -f "$3"; return 1; }
}

# rust_host NAME: print the Rust host triple of this machine, or fail with
# a message prefixed NAME on a machine the rustup-init pins do not cover.
rust_host() {
  case $(uname -m) in
    x86_64) echo x86_64-unknown-linux-gnu ;;
    aarch64) echo aarch64-unknown-linux-gnu ;;
    *) echo "$1: unsupported machine $(uname -m)" >&2; return 1 ;;
  esac
}

# rustup_pinned NAME DIR MANIFEST_URL MANIFEST_SHA256 TOOLCHAIN [ARGS...]:
# install TOOLCHAIN with rustup, pinned. RUSTUP_HOME and CARGO_HOME must be
# exported, with $CARGO_HOME/bin on PATH; DIR holds the downloads.
#
# rustup-init is pinned by version and SHA-256 and installed once. The
# toolchain is pinned by the SHA-256 of its channel manifest at
# MANIFEST_URL, and installed with `rustup toolchain install` plus ARGS
# (targets, components). rustup checks every component it installs against
# that manifest's hashes, and this checks that the manifest rustup
# installed from lists only hashes the pinned manifest lists. Then it
# exports RUSTUP_TOOLCHAIN=TOOLCHAIN. NAME prefixes the messages.
rustup_pinned() {
  _rp_name=$1 _rp_dir=$2 _rp_url=$3 _rp_sum=$4 _rp_toolchain=$5
  shift 5
  _rp_host=$(rust_host "$_rp_name")
  _rp_version=1.29.2
  case $_rp_host in
    x86_64-*) _rp_init_sum=5be191e8c70a5007074254cb74d78dbfdd25cd5a61c27de7b8e5410122ec24f4 ;;
    aarch64-*) _rp_init_sum=a9c168dbea81a84671c6b7a5c1795cb0eb699020110d107ddfca427bd797e697 ;;
  esac
  if [ ! -x "$CARGO_HOME/bin/rustup" ]; then
    fetch "https://static.rust-lang.org/rustup/archive/$_rp_version/$_rp_host/rustup-init" \
      "$_rp_init_sum" "$_rp_dir/rustup-init"
    chmod +x "$_rp_dir/rustup-init"
    "$_rp_dir/rustup-init" -y --quiet --no-modify-path --no-update-default-toolchain \
      --profile minimal --default-toolchain none
  fi
  fetch "$_rp_url" "$_rp_sum" "$_rp_dir/channel.toml"
  rustup toolchain install --no-self-update --profile minimal "$@" "$_rp_toolchain"
  # rustup keeps the manifest it installed from, rewritten (so not byte for
  # byte): every hash in it must be one the pinned manifest lists.
  _rp_installed=$RUSTUP_HOME/toolchains/$_rp_toolchain-$_rp_host/lib/rustlib/multirust-channel-manifest.toml
  grep -oE '[0-9a-f]{64}' "$_rp_dir/channel.toml" | sort -u >"$_rp_dir/pinned.sums"
  _rp_extra=$(grep -oE '[0-9a-f]{64}' "$_rp_installed" | sort -u | grep -vxFf "$_rp_dir/pinned.sums" || true)
  if [ -n "$_rp_extra" ] || ! grep -q '[0-9a-f]\{64\}' "$_rp_installed"; then
    echo "$_rp_name: $_rp_installed does not match the pinned channel manifest" >&2
    exit 1
  fi
  export RUSTUP_TOOLCHAIN="$_rp_toolchain"
  rustc --version
}

# build_pcre2test DIR OUT: build upstream's pcre2test as the conformance
# modes run it on cg-pcre2: copy tests/upstream/src into DIR (an empty
# directory), apply tests/upstream/patches there, and compile it to OUT
# with 8-, 16- and 32-bit support (config.h, CG_PCRE2_PCRE2TEST_WIDE) against
# include/pcre2.h and the libraries in target/release. Run from the
# repository root.
build_pcre2test() {
  _bp_root=$(pwd)
  _bp_up=$_bp_root/tests/upstream
  cp "$_bp_up"/src/* "$1/"
  # git apply runs outside any repository here, so it acts as plain patch.
  for _bp_p in "$_bp_up"/patches/*.patch; do
    (cd "$1" && git apply -p1 "$_bp_p")
  done
  cc -std=gnu99 -O1 -DHAVE_CONFIG_H -DCG_PCRE2_PCRE2TEST_WIDE -I"$_bp_up" -I"$1" \
    -I"$_bp_root/include" -o "$2" "$1/pcre2test.c" \
    -L"$(sh "$_bp_root/scripts/target-dir.sh")/release" -lpcre2-posix -lpcre2-8 -lpcre2-16 -lpcre2-32
}

# build_pcre2test_ref DIR OUT: build upstream's pcre2test as it runs on
# Wolfi's libpcre2: copy tests/upstream/src into DIR (an empty directory),
# unpatched (the patches call cg-pcre2's own exports), and compile it to
# OUT with 8-, 16- and 32-bit support and the JIT layout of its match
# context (SUPPORT_JIT), with Wolfi's pcre2.h, against the libraries in
# /usr/lib. pcre2_printint_inc.h is not vendored; /B listings are
# normalized away, so a stand-in prints only the closing rule the real
# listing ends with (pcre2test.c includes it once per width). Run from the
# repository root.
build_pcre2test_ref() {
  _bp_up=$(pwd)/tests/upstream
  cp "$_bp_up"/src/* "$1/"
  cat >"$1/pcre2_printint_inc.h" <<'EOF'
/* ci/lib.sh build_pcre2test_ref: stand-in for pcre2_printint_inc.h (not
vendored). normalize.awk replaces every /B listing with a fixed line. */
#define pcre2_printint PCRE2_SUFFIX(pcre2_printint_)
static void pcre2_printint(pcre2_code *re, FILE *f, BOOL print_lengths)
{
(void)re;
(void)print_lengths;
fprintf(f, "------------------------------------------------------------------\n");
}
EOF
  cc -std=gnu99 -O1 -DHAVE_CONFIG_H -DSUPPORT_JIT -DCG_PCRE2_PCRE2TEST_WIDE -I"$_bp_up" \
    -I"$1" -o "$2" "$1/pcre2test.c" \
    /usr/lib/libpcre2-posix.so.3 /usr/lib/libpcre2-8.so.0 \
    /usr/lib/libpcre2-16.so.0 /usr/lib/libpcre2-32.so.0
}
