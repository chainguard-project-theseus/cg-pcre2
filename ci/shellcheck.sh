#!/bin/sh
# ci/shellcheck.sh: lint ci/*.sh, scripts/*.sh, bench/*.sh, bench/*/*.sh,
# tests/consumers/*/*.sh and tests/corpora/*.sh (the lint / shellcheck
# check). The kit's scripts come from the theseus-proved-port package,
# and the kit's own CI lints them.
# Wolfi does not package the linter, so this fetches the pinned upstream
# release with ci/lib.sh's `fetch` (retried, SHA-256 checked; the digests
# GitHub publishes for the release assets) before running it.
#
#   ci/shellcheck.sh --self-test   fetch against a local server that
#                                  answers HTTP 618 (#2012; the check
#                                  named lint / shellcheck-self-test)
set -eu
# shellcheck source=ci/lib.sh
. "$(dirname "$0")/lib.sh"

# self_test: fetch must recover from one transient bad response, and must
# still fail when every answer is bad or the bytes are wrong (#2012). A
# local socat server answers by the mode in $st/mode: `once` gives HTTP 618
# to the first request and the payload after that, `always` gives 618 to
# every request. Without curl's --retry-all-errors the `once` case fails.
self_test() {
  st=$(mktemp -d)
  failed=0
  printf 'pinned payload\n' > "$st/payload"
  want=$(sha256sum "$st/payload" | awk '{print $1}')
  cat > "$st/respond" <<'EOF'
#!/bin/sh
# One HTTP exchange: read the request head, count it, answer by the mode.
while IFS= read -r line; do
  line=$(printf '%s' "$line" | tr -d '\r')
  [ -z "$line" ] && break
done
echo request >> "$ST/requests"
if [ "$(cat "$ST/mode")" = always ] || [ "$(wc -l < "$ST/requests")" -eq 1 ]; then
  printf 'HTTP/1.1 618 Transient\r\nContent-Length: 0\r\nConnection: close\r\n\r\n'
else
  printf 'HTTP/1.1 200 OK\r\nContent-Length: %s\r\nConnection: close\r\n\r\n' \
    "$(wc -c < "$ST/payload")"
  cat "$ST/payload"
fi
EOF
  chmod +x "$st/respond"
  port=18612
  ST="$st" socat "TCP-LISTEN:$port,bind=127.0.0.1,reuseaddr,fork" \
    "SYSTEM:$st/respond" &
  server=$!
  trap 'kill "$server" 2>/dev/null || true; rm -rf "$st"' EXIT
  sleep 1
  url="http://127.0.0.1:$port/payload"
  export FETCH_PROTO='=http'

  # check NAME WANT GOT
  check() {
    if [ "$2" = "$3" ]; then
      echo "ok: $1"
    else
      echo "FAIL: $1 (want $2, got $3)"
      failed=1
    fi
  }
  # run_case MODE SHA256 FILE: reset the server, fetch, print fetch's status.
  run_case() {
    echo "$1" > "$st/mode"
    : > "$st/requests"
    rc=0
    fetch "$url" "$2" "$3" > "$st/log" 2>&1 || rc=$?
    echo "$rc"
  }
  hash_of() {
    if [ -e "$1" ]; then sha256sum "$1" | awk '{print $1}'; else echo absent; fi
  }
  requests() { wc -l < "$st/requests" | tr -d ' '; }

  check "618 then 200: fetch succeeds" 0 "$(run_case once "$want" "$st/got")"
  check "618 then 200: the bytes are the payload's" "$want" "$(hash_of "$st/got")"
  check "618 then 200: the server saw two requests" 2 "$(requests)"

  check "wrong SHA-256: fetch fails" 1 "$(run_case once 0000 "$st/bad")"
  check "wrong SHA-256: no file is kept" absent "$(hash_of "$st/bad")"

  check "618 every time: fetch fails" 1 "$(run_case always "$want" "$st/never")"
  check "618 every time: six requests (five retries)" 6 "$(requests)"
  check "618 every time: no file is kept" absent "$(hash_of "$st/never")"

  [ "$failed" = 0 ] || { cat "$st/log"; return 1; }
}

if [ "${1:-}" = --self-test ]; then
  self_test
  exit
fi

version=v0.11.0
case $(uname -m) in
  x86_64) sum=8c3be12b05d5c177a04c29e3c78ce89ac86f1595681cab149b65b97c4e227198 ;;
  aarch64) sum=12b331c1d2db6b9eb13cfca64306b1b157a86eb69db83023e261eaa7e7c14588 ;;
  *) echo "unsupported machine $(uname -m)" >&2; exit 1 ;;
esac
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
tarball=$dir/shellcheck.tar.xz
fetch "https://github.com/koalaman/shellcheck/releases/download/$version/shellcheck-$version.linux.$(uname -m).tar.xz" \
  "$sum" "$tarball"
tar -xJf "$tarball" -C "$dir"
"$dir/shellcheck-$version/shellcheck" --version
# A glob in this loop that matches nothing is dropped, not passed on.
set -- ci/*.sh scripts/*.sh
for f in bench/*.sh bench/*/*.sh tests/consumers/*/*.sh tests/corpora/*.sh; do
  if [ -f "$f" ]; then set -- "$@" "$f"; fi
done
"$dir/shellcheck-$version/shellcheck" "$@"
