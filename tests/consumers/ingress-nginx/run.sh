#!/bin/sh
# tests/consumers/ingress-nginx/run.sh: a differential on the nginx of
# Wolfi's ingress-nginx-controller (README.md). The package's prebuilt
# /usr/bin/nginx serves nginx.conf, whose regexes take the forms the
# controller's template generates, and answers the fixed request list in
# `requests`, once on the system libpcre2-8 and once on cg-pcre2's; each
# request whose status or body (which carries the captures) differs is a
# failing id (the request's id). Both run twice: as the controller runs
# nginx (no pcre_jit), and with `pcre_jit on;` (ids prefixed `jit/`).
# `start` (`jit/start`) is nginx failing to start on cg-pcre2.
set -eu

here=$(cd "$(dirname "$0")" && pwd)
nginx=/usr/bin/nginx
port=18080

[ -x "$nginx" ] || { echo "no $nginx (packages: ingress-nginx-controller-1.15)"; exit 1; }
"$nginx" -V 2>&1 | sed -n 's/^nginx version: /ingress-nginx-controller nginx: /p'
apk info -e ingress-nginx-controller-1.15 > /dev/null 2>&1 &&
  apk list -I ingress-nginx-controller-1.15 2> /dev/null | sed 's/^/package: /' || true

# The proof the harness requires: this nginx initialized cg-pcre2's library.
sh "$CG_PCRE2_HARNESS" loaded "$nginx" -V

# serve LABEL JIT [LIBDIR]: start nginx (pcre_jit JIT, LD_LIBRARY_PATH=
# LIBDIR if given) with its prefix in LABEL/, send every request, write
# LABEL/results (ID<TAB>STATUS<TAB>BODY, the body's newlines as \n) and
# stop it. Returns 1 if nginx did not start.
serve() {
  p=$CG_PCRE2_WORK/$1
  rm -rf "$p"
  mkdir -p "$p/conf" "$p/logs" "$p/tmp"
  cp "$here/nginx.conf" "$p/conf/nginx.conf"
  {
    # As root, the workers would run as the build's www-data user.
    [ "$(id -u)" != 0 ] || echo 'user root;'
    echo "pcre_jit $2;"
  } > "$p/conf/run.conf"
  LD_LIBRARY_PATH=${3:-} "$nginx" -p "$p/" -c conf/nginx.conf -e logs/error.log \
    > "$p/logs/stdout" 2>&1 &
  pid=$!
  i=0
  until curl -s -o /dev/null "http://127.0.0.1:$port/healthz"; do
    i=$((i + 1))
    if [ "$i" -gt 100 ] || ! kill -0 "$pid" 2> /dev/null; then
      kill "$pid" 2> /dev/null || true
      wait "$pid" 2> /dev/null || true
      echo "  nginx did not start on $1:"
      sed 's/^/    /' "$p/logs/stdout" "$p/logs/error.log" 2> /dev/null | tail -n 10
      return 1
    fi
    sleep 0.1
  done
  : > "$p/results"
  grep -v '^#' "$here/requests" | while read -r id host path header; do
    [ -n "$id" ] || continue
    rc=0
    status=$(curl -sS -g --path-as-is --max-time 10 -o "$p/body" \
      -w '%{http_code}' -H "Host: $host" ${header:+-H "$header"} \
      "http://127.0.0.1:$port$path" 2> "$p/curl.err") || rc=$?
    [ "$rc" = 0 ] || status="curl-exit-$rc"
    printf '%s\t%s\t%s\n' "$id" "$status" \
      "$(awk '{ printf "%s\\n", $0 }' "$p/body" 2> /dev/null)" >> "$p/results"
  done
  kill "$pid"
  wait "$pid" 2> /dev/null || true
  # A worker that died, or a regex nginx could not run, logs [alert],
  # [crit] or [error]; keep them for the log.
  grep -E '\[(alert|crit|emerg)\]' "$p/logs/error.log" | sed 's/^/  /' | tail -n 5 || true
}

# pass PREFIX JIT: the differential with pcre_jit JIT.
pass() {
  base=${1}system pcre=${1}cg-pcre2
  echo "== pcre_jit $2: system libpcre2-8"
  serve "$base" "$2" || { echo "nginx failed on the system libpcre2-8"; exit 1; }
  # The system run is the reference: every request got an answer.
  if grep -q "$(printf '\tcurl-exit-')" "$CG_PCRE2_WORK/$base/results"; then
    grep "$(printf '\tcurl-exit-')" "$CG_PCRE2_WORK/$base/results"
    echo "requests failed on the system libpcre2-8"
    exit 1
  fi
  echo "  $(wc -l < "$CG_PCRE2_WORK/$base/results" | tr -d ' ') responses"
  echo "== pcre_jit $2: cg-pcre2"
  if ! serve "$pcre" "$2" "$CG_PCRE2_LIB"; then
    echo "${1}start" >> "$CG_PCRE2_FAILURES"
    return 0
  fi
  echo "  $(wc -l < "$CG_PCRE2_WORK/$pcre/results" | tr -d ' ') responses"
  # Requests whose status or body differ, by id.
  awk -F '\t' -v pre="$1" '
    NR == FNR { want[$1] = $0; next }
    { seen[$1] = 1 }
    !($1 in want) || want[$1] != $0 {
      print pre $1
      print "differs: " pre $1 > "/dev/stderr"
      print "  system: " want[$1] > "/dev/stderr"
      print "  cg-pcre2:  " $0 > "/dev/stderr"
    }
    END { for (id in want) if (!(id in seen)) print pre id }
  ' "$CG_PCRE2_WORK/$base/results" "$CG_PCRE2_WORK/$pcre/results" 2>&1 >> "$CG_PCRE2_FAILURES" |
    sed 's/^/  /'
}

pass "" off
pass jit/ on
echo "failing ids: $(sort -u "$CG_PCRE2_FAILURES" | wc -l | tr -d ' ')"
