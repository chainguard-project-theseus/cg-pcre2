#!/bin/sh
# bench/consumers/varnish.sh: Wolfi's varnish (varnishd, linked against
# libpcre2-8, pcre2_jit_compilation on) running varnish/bench.vcl, whose
# vcl_recv cleans the URL and cookies with regsub and regsuball, detects
# the device and language with `~`, routes the URL through 20 `~` matches
# and answers from vcl_synth. wrk (built from its pinned release, as in
# nginx.sh) walks varnish/requests.txt. The answer to each request is
# compared first; then CB_REPS runs of wrk per library, each against a
# fresh varnishd, report the median requests per second. Run by run.sh
# (README.md); lib.sh does the comparing and reporting.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"
: "${CB_DURATION:?}"

wrk_version=4.2.0
wrk_sha256=e255f696bff6e329f5d19091da6b06164b8d59d62cb9e673625bdcd27fe7bdad
port=18183
wrk_threads=4
wrk_conns=128

varnishd=/usr/sbin/varnishd
readelf -d "$varnishd" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  die "varnish: $varnishd is not linked against libpcre2-8.so.0"
prove "$varnishd" -V

# wrk, built once against Wolfi's luajit and openssl (nginx.sh's build).
wrk=$CB_WORK/wrk-$wrk_version/wrk
if [ ! -x "$wrk" ]; then
  tarball=$(fetch "https://codeload.github.com/wg/wrk/tar.gz/refs/tags/$wrk_version" \
    "$wrk_sha256" "wrk-$wrk_version.tar.gz")
  rm -rf "$CB_WORK/wrk-$wrk_version"
  tar -xzf "$tarball" -C "$CB_WORK"
  echo "varnish: building wrk $wrk_version"
  (cd "$CB_WORK/wrk-$wrk_version" &&
    CFLAGS=-I/usr/include/luajit-2.1 make -j"$(nproc)" WITH_LUAJIT=/usr \
      WITH_OPENSSL=/usr VER=$wrk_version > build.log 2>&1) ||
    { tail -n 20 "$CB_WORK/wrk-$wrk_version/build.log"; die "varnish: wrk build failed"; }
fi
echo "varnish: $("$varnishd" -V 2>&1 | head -n 1), $("$wrk" -v 2>&1 | head -n 1 | cut -d' ' -f1-2)"

# start LIB DIR: start varnishd on LIB in DIR and wait until it answers.
# stop DIR: stop it and wait until it is gone. -j none: no jail, as root.
start() {
  rm -rf "$2/n"
  on "$1" "$varnishd" -j none -n "$2/n" -a "127.0.0.1:$port" \
    -f "$CB_DIR/varnish/bench.vcl" -s malloc,64m -P "$2/varnishd.pid" \
    > "$2/varnishd.log" 2>&1 < /dev/null ||
    { cat "$2/varnishd.log" >&2; die "varnish: start on $1 failed"; }
  n=0
  until curl -sf -o /dev/null "http://127.0.0.1:$port/"; do
    n=$((n + 1))
    [ "$n" -lt 100 ] || { cat "$2/varnishd.log" >&2; die "varnish: no answer on $1"; }
    sleep 0.1
  done
}
stop() {
  pid=$(cat "$1/varnishd.pid")
  kill "$pid"
  n=0
  while kill -0 "$pid" 2> /dev/null; do
    n=$((n + 1))
    [ "$n" -lt 200 ] || die "varnish: pid $pid did not stop"
    sleep 0.1
  done
}

c=recv
d=$CB_WORK/out/varnish/$c
rm -rf "$d"
mkdir -p "$d"
requests=$CB_DIR/varnish/requests.txt
tab=$(printf '\t')
# The answers: each request and its body, on each library.
for l in pcre2 cg-pcre2; do
  start "$l" "$d"
  sed -e '/^#/d' -e '/^$/d' "$requests" |
    while IFS=$tab read -r path ua cookie lang; do
      set -- -H "User-Agent: $ua"
      [ "$cookie" = - ] || set -- "$@" -H "Cookie: $cookie"
      [ "$lang" = - ] || set -- "$@" -H "Accept-Language: $lang"
      printf '%s %s\n' "$path" "$(curl -sg --path-as-is "$@" "http://127.0.0.1:$port$path" < /dev/null)"
    done > "$d/answers.$l"
  stop "$d"
done
same varnish "$c" "$d/answers.pcre2" "$d/answers.cg-pcre2"
# requests.txt reaches every route, the miss and every device.
hit=$(sed -n 's/.* route=\([0-9a-z]*\) .*/\1/p' "$d/answers.pcre2" | sort -u | wc -l | tr -d ' ')
dev=$(sed -n 's/.* device=\([a-z]*\) .*/\1/p' "$d/answers.pcre2" | sort -u | wc -l | tr -d ' ')
[ "$hit" = 21 ] && [ "$dev" = 4 ] ||
  die "varnish: requests.txt reaches $hit of 21 routes and $dev of 4 devices ($d/answers.pcre2)"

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
      -s "$CB_DIR/varnish/requests.lua" "http://127.0.0.1:$port" \
      -- "$requests" > "$d/wrk.$l.$i" 2>&1 ||
      { cat "$d/wrk.$l.$i"; die "varnish: wrk failed on $l"; }
    # Peak RSS of the server and its workers, before they stop.
    hwm "$(cat "$d/varnishd.pid")" >> "$d/rss.$l"
    stop "$d"
    if grep -q 'Socket errors\|Non-2xx' "$d/wrk.$l.$i"; then
      echo "varnish: $l run $i: $(grep 'Socket errors\|Non-2xx' "$d/wrk.$l.$i" | paste -sd ' ' -)"
    fi
    rps=$(sed -n 's/^Requests\/sec: *//p' "$d/wrk.$l.$i")
    [ -n "$rps" ] || { cat "$d/wrk.$l.$i"; die "varnish: no Requests/sec from wrk"; }
    echo "$rps" >> "$d/rps.$l"
  done
done
report varnish "$c" req/s "$(median < "$d/rps.pcre2")" "$(median < "$d/rps.cg-pcre2")" \
  "21 routes, $(summary "$d/answers.pcre2")" \
  "$d/rps.pcre2" "$d/rps.cg-pcre2" "$d/rss.pcre2" "$d/rss.cg-pcre2"
