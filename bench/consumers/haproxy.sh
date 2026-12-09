#!/bin/sh
# bench/consumers/haproxy.sh: Wolfi's haproxy (haproxy-3.4, USE_PCRE2_JIT:
# every regex is JIT-compiled, with no switch to turn it off) answering
# each request itself with `http-request return`, so there is no backend.
# Two cases, both over the 50 routes of haproxy/routes.txt:
#
#   acl       two hdr_reg User-Agent classifiers, then one path_reg ACL per
#             route, tried in order by the `http-request return` rules;
#   map-regm  one map_regm lookup of the path in the 50 routes, whose
#             answer carries the regex's groups (\1, \2, ...).
#
# Each pattern sits alone in its ACL, and map_regm never caches, so
# haproxy's pattern LRU cache (used only for reg lists of 5 or more) does
# not skip the regexes. wrk (built from its pinned release: Wolfi does not
# package it) walks haproxy/paths.txt. Each answer to each path is
# compared first; then CB_REPS runs of wrk per library, each against a
# freshly started haproxy, report the median requests per second. Run by
# run.sh (README.md); lib.sh does the comparing and reporting.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"
: "${CB_DURATION:?}"

wrk_version=4.2.0
wrk_sha256=e255f696bff6e329f5d19091da6b06164b8d59d62cb9e673625bdcd27fe7bdad
port=18183
threads=4
wrk_threads=4
wrk_conns=128
ua='Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/130.0.0.0 Safari/537.36'

haproxy=/usr/sbin/haproxy
readelf -d "$haproxy" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  die "haproxy: $haproxy is not linked against libpcre2-8.so.0"
"$haproxy" -vv 2>&1 | grep -q -e '+PCRE2_JIT ' || die "haproxy: $haproxy is built without PCRE2_JIT"
prove "$haproxy" -vv

# wrk, built once against Wolfi's luajit and openssl (as nginx.sh does).
wrk=$CB_WORK/wrk-$wrk_version/wrk
if [ ! -x "$wrk" ]; then
  tarball=$(fetch "https://codeload.github.com/wg/wrk/tar.gz/refs/tags/$wrk_version" \
    "$wrk_sha256" "wrk-$wrk_version.tar.gz")
  rm -rf "$CB_WORK/wrk-$wrk_version"
  tar -xzf "$tarball" -C "$CB_WORK"
  echo "haproxy: building wrk $wrk_version"
  (cd "$CB_WORK/wrk-$wrk_version" &&
    CFLAGS=-I/usr/include/luajit-2.1 make -j"$(nproc)" WITH_LUAJIT=/usr \
      WITH_OPENSSL=/usr VER=$wrk_version > build.log 2>&1) ||
    { tail -n 20 "$CB_WORK/wrk-$wrk_version/build.log"; die "haproxy: wrk build failed"; }
fi
echo "haproxy: $("$haproxy" -v 2>&1 | head -n 1), $("$wrk" -v 2>&1 | head -n 1 | cut -d' ' -f1-2)"
echo "haproxy: PCRE2 on cg-pcre2: $(on cg-pcre2 "$haproxy" -vv 2>&1 | grep -e 'PCRE2 library' | sed 's/^ *//')"

routes() { sed -e '/^#/d' -e '/^$/d' "$CB_DIR/haproxy/routes.txt"; }

# conf DIR CASE: write DIR/haproxy.cfg (and DIR/routes.map) for CASE.
conf() {
  mkdir -p "$1"
  {
    cat << CONF
global
  nbthread $threads
  maxconn 20000
  pidfile $1/haproxy.pid
  daemon
defaults
  mode http
  timeout connect 5s
  timeout client 30s
  timeout server 30s
frontend bench
  bind 127.0.0.1:$port
CONF
    case $2 in
      acl)
        cat << 'CONF'
  acl ua_bot hdr_reg(user-agent) -i 'bot|crawl|spider|slurp|curl|wget|python-requests|go-http-client|okhttp'
  acl ua_mobile hdr_reg(user-agent) -i 'android|iphone|ipad|ipod|mobile|blackberry|opera mini|windows phone'
  http-request set-var(txn.ua) str(bot) if ua_bot
  http-request set-var(txn.ua) str(mobile) if !ua_bot ua_mobile
CONF
        # A leading (?i) becomes -i: haproxy warns on a pattern starting "(".
        routes | awk -F '\t' '{ re = $1; i = ""
          if (substr(re, 1, 4) == "(?i)") { re = substr(re, 5); i = "-i " }
          printf "  acl r%d path_reg %s'\''%s'\''\n", NR, i, re }'
        routes | awk -F '\t' '{ printf "  http-request return status 200 content-type text/plain lf-string \"route=%d ua=%%[var(txn.ua,browser)]\\n\" if r%d\n", NR, NR }'
        printf '%s\n' '  http-request return status 404 content-type text/plain lf-string "route=none ua=%[var(txn.ua,browser)]\n"'
        ;;
      map-regm)
        routes | awk -F '\t' '{ print $1 "\t" $2 }' > "$1/routes.map"
        printf '  http-request return status 200 content-type text/plain lf-string "%%[path,map_regm(%s/routes.map,route=none)]\\n"\n' "$1"
        ;;
    esac
  } > "$1/haproxy.cfg"
  "$haproxy" -c -f "$1/haproxy.cfg" > "$1/check.log" 2>&1 ||
    { cat "$1/check.log" >&2; die "haproxy: $1/haproxy.cfg is not valid"; }
  ! grep -q WARNING "$1/check.log" || { cat "$1/check.log" >&2; die "haproxy: $1/haproxy.cfg has warnings"; }
}

# start LIB DIR: start haproxy on LIB with DIR/haproxy.cfg and wait until
# it answers. stop DIR: stop it and wait until it is gone.
start() {
  on "$1" "$haproxy" -f "$2/haproxy.cfg" > "$2/haproxy.log" 2>&1 < /dev/null ||
    { cat "$2/haproxy.log" >&2; die "haproxy: start on $1 failed"; }
  n=0
  until curl -s -o /dev/null "http://127.0.0.1:$port/healthz"; do
    n=$((n + 1))
    [ "$n" -lt 100 ] || { cat "$2/haproxy.log" >&2; die "haproxy: no answer on $1"; }
    sleep 0.1
  done
}
stop() {
  pid=$(cat "$1/haproxy.pid")
  kill -TERM "$pid"
  n=0
  while kill -0 "$pid" 2> /dev/null; do
    n=$((n + 1))
    [ "$n" -lt 200 ] || die "haproxy: pid $pid did not stop"
    sleep 0.1
  done
}

nroutes=$(routes | wc -l | tr -d ' ')
for c in acl map-regm; do
  d=$CB_WORK/out/haproxy/$c
  rm -rf "$d"
  conf "$d" "$c"
  # The answers: each path and its body, on each library.
  for l in pcre2 cg-pcre2; do
    start "$l" "$d"
    while read -r p; do
      printf '%s %s\n' "$p" "$(curl -sg --path-as-is -A "$ua" "http://127.0.0.1:$port$p" < /dev/null)"
    done < "$CB_DIR/haproxy/paths.txt" > "$d/answers.$l"
    stop "$d"
  done
  same haproxy "$c" "$d/answers.pcre2" "$d/answers.cg-pcre2"
  # paths.txt reaches every route.
  hit=$(sed -n 's/.* route=\([0-9][0-9]*\).*/\1/p' "$d/answers.pcre2" | sort -u | wc -l | tr -d ' ')
  [ "$hit" = "$nroutes" ] ||
    die "haproxy: paths.txt reaches $hit of the $nroutes routes ($d/answers.pcre2)"

  : > "$d/rps.pcre2"
  : > "$d/rps.cg-pcre2"
  : > "$d/rss.pcre2"
  : > "$d/rss.cg-pcre2"
  i=0
  while [ "$i" -lt "$CB_REPS" ]; do
    i=$((i + 1))
    order="pcre2 cg-pcre2"
    [ $((i % 2)) = 1 ] || order="cg-pcre2 pcre2"
    for l in $order; do
      start "$l" "$d"
      "$wrk" -t"$wrk_threads" -c"$wrk_conns" -d"$CB_DURATION" \
        -s "$CB_DIR/haproxy/requests.lua" "http://127.0.0.1:$port" \
        -- "$CB_DIR/haproxy/paths.txt" "$ua" > "$d/wrk.$l.$i" 2>&1 ||
        { cat "$d/wrk.$l.$i"; die "haproxy: wrk failed on $l"; }
      # Peak RSS of the server and its workers, before they stop.
      hwm "$(cat "$d/haproxy.pid")" >> "$d/rss.$l"
      stop "$d"
      if grep -q 'Socket errors' "$d/wrk.$l.$i"; then
        echo "haproxy: $l run $i: $(grep 'Socket errors' "$d/wrk.$l.$i")"
      fi
      rps=$(sed -n 's/^Requests\/sec: *//p' "$d/wrk.$l.$i")
      [ -n "$rps" ] || { cat "$d/wrk.$l.$i"; die "haproxy: no Requests/sec from wrk"; }
      echo "$rps" >> "$d/rps.$l"
    done
  done
  report haproxy "$c" req/s "$(median < "$d/rps.pcre2")" "$(median < "$d/rps.cg-pcre2")" \
    "$nroutes routes, $(summary "$d/answers.pcre2")" \
    "$d/rps.pcre2" "$d/rps.cg-pcre2" "$d/rss.pcre2" "$d/rss.cg-pcre2"
done
