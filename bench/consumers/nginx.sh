#!/bin/sh
# bench/consumers/nginx.sh: Wolfi's nginx (nginx-mainline, linked against
# libpcre2-8) serving the 50 regex locations of nginx/routes.txt, each of
# which answers its route id, under wrk (built from its pinned release:
# Wolfi does not package it) walking nginx/paths.txt. Two cases: nginx's
# default (`pcre_jit off`) and `pcre_jit on`. Each answer to each path is
# compared first; then CB_REPS runs of wrk per library, each against a
# freshly started nginx, report the median requests per second. Run by
# run.sh (README.md); lib.sh does the comparing and reporting.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"
: "${CB_DURATION:?}"

wrk_version=4.2.0
wrk_sha256=e255f696bff6e329f5d19091da6b06164b8d59d62cb9e673625bdcd27fe7bdad
port=18182
workers=4
wrk_threads=4
wrk_conns=128

nginx=/usr/bin/nginx
readelf -d "$nginx" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  die "nginx: $nginx is not linked against libpcre2-8.so.0"
prove "$nginx" -V

# wrk, built once against Wolfi's luajit and openssl.
wrk=$CB_WORK/wrk-$wrk_version/wrk
if [ ! -x "$wrk" ]; then
  tarball=$(fetch "https://codeload.github.com/wg/wrk/tar.gz/refs/tags/$wrk_version" \
    "$wrk_sha256" "wrk-$wrk_version.tar.gz")
  rm -rf "$CB_WORK/wrk-$wrk_version"
  tar -xzf "$tarball" -C "$CB_WORK"
  echo "nginx: building wrk $wrk_version"
  (cd "$CB_WORK/wrk-$wrk_version" &&
    CFLAGS=-I/usr/include/luajit-2.1 make -j"$(nproc)" WITH_LUAJIT=/usr \
      WITH_OPENSSL=/usr VER=$wrk_version > build.log 2>&1) ||
    { tail -n 20 "$CB_WORK/wrk-$wrk_version/build.log"; die "nginx: wrk build failed"; }
fi
echo "nginx: $("$nginx" -v 2>&1), $("$wrk" -v 2>&1 | head -n 1 | cut -d' ' -f1-2)"

# conf DIR JIT: write DIR/nginx.conf, with pcre_jit JIT (on or off).
conf() {
  mkdir -p "$1/tmp"
  user=
  [ "$(id -u)" != 0 ] || user='user root;'
  {
    cat << CONF
$user
worker_processes $workers;
pid $1/nginx.pid;
error_log $1/error.log warn;
pcre_jit $2;
events { worker_connections 4096; }
http {
  access_log off;
  keepalive_requests 1000000;
  client_body_temp_path $1/tmp/body;
  proxy_temp_path $1/tmp/proxy;
  fastcgi_temp_path $1/tmp/fastcgi;
  uwsgi_temp_path $1/tmp/uwsgi;
  scgi_temp_path $1/tmp/scgi;
  server {
    listen 127.0.0.1:$port;
    location / { return 404 "route=none\n"; }
CONF
    sed -e '/^#/d' -e '/^$/d' "$CB_DIR/nginx/routes.txt" |
      awk -F '\t' '{ printf "    location %s \"%s\" { return 200 \"route=%d\\n\"; }\n", $1, $2, NR }'
    echo "  }"
    echo "}"
  } > "$1/nginx.conf"
}

# start LIB DIR: start nginx on LIB with DIR/nginx.conf and wait until it
# answers. stop DIR: stop it and wait until it is gone.
start() {
  on "$1" "$nginx" -p "$2" -e "$2/error.log" -c "$2/nginx.conf" < /dev/null ||
    { cat "$2/error.log" >&2; die "nginx: start on $1 failed"; }
  n=0
  until curl -sf -o /dev/null "http://127.0.0.1:$port/healthz"; do
    n=$((n + 1))
    [ "$n" -lt 100 ] || { cat "$2/error.log" >&2; die "nginx: no answer on $1"; }
    sleep 0.1
  done
}
stop() {
  pid=$(cat "$1/nginx.pid")
  kill -QUIT "$pid"
  n=0
  while kill -0 "$pid" 2> /dev/null; do
    n=$((n + 1))
    [ "$n" -lt 200 ] || die "nginx: pid $pid did not stop"
    sleep 0.1
  done
}

nroutes=$(sed -e '/^#/d' -e '/^$/d' "$CB_DIR/nginx/routes.txt" | wc -l | tr -d ' ')
for jit in off on; do
  c=locations
  [ "$jit" = off ] || c=locations-jit
  d=$CB_WORK/out/nginx/$c
  rm -rf "$d"
  conf "$d" "$jit"
  # The answers: each path and its body, on each library.
  for l in pcre2 cg-pcre2; do
    start "$l" "$d"
    while read -r p; do
      printf '%s %s\n' "$p" "$(curl -sg --path-as-is "http://127.0.0.1:$port$p" < /dev/null)"
    done < "$CB_DIR/nginx/paths.txt" > "$d/answers.$l"
    stop "$d"
  done
  same nginx "$c" "$d/answers.pcre2" "$d/answers.cg-pcre2"
  # paths.txt reaches every route.
  hit=$(sed -n 's/.* route=\([0-9][0-9]*\)$/\1/p' "$d/answers.pcre2" | sort -u | wc -l | tr -d ' ')
  [ "$hit" = "$nroutes" ] ||
    die "nginx: paths.txt reaches $hit of the $nroutes routes ($d/answers.pcre2)"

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
        -s "$CB_DIR/nginx/requests.lua" "http://127.0.0.1:$port" \
        -- "$CB_DIR/nginx/paths.txt" > "$d/wrk.$l.$i" 2>&1 ||
        { cat "$d/wrk.$l.$i"; die "nginx: wrk failed on $l"; }
      # Peak RSS of the server and its workers, before they stop.
      hwm "$(cat "$d/nginx.pid")" >> "$d/rss.$l"
      stop "$d"
      if grep -q 'Socket errors' "$d/wrk.$l.$i"; then
        echo "nginx: $l run $i: $(grep 'Socket errors' "$d/wrk.$l.$i")"
      fi
      rps=$(sed -n 's/^Requests\/sec: *//p' "$d/wrk.$l.$i")
      [ -n "$rps" ] || { cat "$d/wrk.$l.$i"; die "nginx: no Requests/sec from wrk"; }
      echo "$rps" >> "$d/rps.$l"
    done
  done
  report nginx "$c" req/s "$(median < "$d/rps.pcre2")" "$(median < "$d/rps.cg-pcre2")" \
    "$nroutes routes, $(summary "$d/answers.pcre2")" \
    "$d/rps.pcre2" "$d/rps.cg-pcre2" "$d/rss.pcre2" "$d/rss.cg-pcre2"
done
