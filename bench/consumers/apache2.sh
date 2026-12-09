#!/bin/sh
# bench/consumers/apache2.sh: Wolfi's Apache httpd (apache2, event MPM,
# linked against libpcre2-8) routing requests with the 50 mod_rewrite rules
# and 7 conditions of apache2/rules.txt, plus 10 <LocationMatch> sections,
# to fixed files that answer "route=N", with no backend. wrk (built from
# its pinned release: Wolfi does not package it) walks apache2/paths.txt.
# Two cases: `rewrite`, the rules in the server configuration (compiled
# once at startup), and `htaccess`, the same rules in an .htaccess file,
# which httpd reads and compiles again on every request. Each answer to each
# path is compared first; then CB_REPS runs of wrk per library, each
# against a freshly started httpd, report the median requests per second.
# Run by run.sh (README.md); lib.sh does the comparing and reporting.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"
: "${CB_DURATION:?}"

wrk_version=4.2.0
wrk_sha256=e255f696bff6e329f5d19091da6b06164b8d59d62cb9e673625bdcd27fe7bdad
port=18183
wrk_threads=4
wrk_conns=128
mods=/usr/lib/apache2/modules

httpd=/usr/bin/httpd
readelf -d "$httpd" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  die "apache2: $httpd is not linked against libpcre2-8.so.0"

# Wolfi's httpd carries DT_RPATH /usr/lib, which the loader searches before
# LD_LIBRARY_PATH, so LD_LIBRARY_PATH alone leaves httpd on Wolfi's
# library. The wrapper preloads the libpcre2-8.so.0 LD_LIBRARY_PATH names;
# the httpd binary is unchanged, and its children inherit the mapping.
mkdir -p "$CB_WORK/apache2"
run=$CB_WORK/apache2/httpd
cat > "$run" << 'WRAP'
#!/bin/sh
if [ -n "${LD_LIBRARY_PATH:-}" ]; then
  LD_PRELOAD=$LD_LIBRARY_PATH/libpcre2-8.so.0
  export LD_PRELOAD
fi
exec /usr/bin/httpd "$@"
WRAP
chmod +x "$run"
echo "apache2: $httpd $(readelf -d "$httpd" | sed -n 's/.*(\(RPATH\|RUNPATH\)).*\[\(.*\)\]/\1 \2/p')"
prove "$run" -v

# wrk, built once against Wolfi's luajit and openssl (as nginx.sh does).
wrk=$CB_WORK/wrk-$wrk_version/wrk
if [ ! -x "$wrk" ]; then
  tarball=$(fetch "https://codeload.github.com/wg/wrk/tar.gz/refs/tags/$wrk_version" \
    "$wrk_sha256" "wrk-$wrk_version.tar.gz")
  rm -rf "$CB_WORK/wrk-$wrk_version"
  tar -xzf "$tarball" -C "$CB_WORK"
  echo "apache2: building wrk $wrk_version"
  (cd "$CB_WORK/wrk-$wrk_version" &&
    CFLAGS=-I/usr/include/luajit-2.1 make -j"$(nproc)" WITH_LUAJIT=/usr \
      WITH_OPENSSL=/usr VER=$wrk_version > build.log 2>&1) ||
    { tail -n 20 "$CB_WORK/wrk-$wrk_version/build.log"; die "apache2: wrk build failed"; }
fi
echo "apache2: $("$httpd" -v | sed -n 's/^Server version: //p'), $("$wrk" -v 2>&1 | head -n 1 | cut -d' ' -f1-2)"

# rules CONTEXT TARGET: rules.txt as mod_rewrite directives. CONTEXT
# server keeps the patterns; htaccess drops their leading / (per-directory
# rules see the path without it). Rule N rewrites to TARGET/N.txt.
rules() {
  sed -e '/^#/d' -e '/^$/d' "$CB_DIR/apache2/rules.txt" |
    awk -F '\t' -v ctx="$1" -v t="$2" '
      function fl(f, x) { f = f (f != "" && x != "" ? "," : "") x; return f == "" ? "" : "[" f "]" }
      $1 == "RewriteCond" { printf "RewriteCond \"%s\" \"%s\" %s\n", $2, $3, fl($4, "") }
      $1 == "RewriteRule" {
        n++; p = $2
        if (ctx == "htaccess") sub(/^\^\//, "^", p)
        printf "RewriteRule \"%s\" \"%s/%d.txt\" %s\n", p, t, n, fl($3, ctx == "htaccess" ? "END" : "L")
      }
      END { printf "RewriteRule \"^\" \"%s/none.txt\" %s\n", t, ctx == "htaccess" ? "[END]" : "[L]" }'
}

# conf DIR CASE: write DIR/httpd.conf and DIR/htdocs for CASE.
conf() {
  rm -rf "$1"
  mkdir -p "$1/htdocs/r" "$1/run"
  n=0
  while [ "$n" -lt "$nroutes" ]; do
    n=$((n + 1))
    printf "route=%d" "$n" > "$1/htdocs/r/$n.txt"
  done
  printf "route=none" > "$1/htdocs/r/none.txt"
  override=None
  user=
  [ "$(id -u)" != 0 ] || user='User #65534
Group #65534'
  if [ "$2" = htaccess ]; then
    override=FileInfo
    { echo "RewriteEngine On"; echo "RewriteBase /"; rules htaccess r; } > "$1/htdocs/.htaccess"
  fi
  {
    cat << CONF
ServerRoot "$1"
ServerName 127.0.0.1
Listen 127.0.0.1:$port
PidFile "$1/httpd.pid"
ErrorLog "$1/error.log"
LogLevel warn
DefaultRuntimeDir "$1/run"
LoadModule mpm_event_module $mods/mod_mpm_event.so
LoadModule unixd_module $mods/mod_unixd.so
LoadModule authz_core_module $mods/mod_authz_core.so
LoadModule headers_module $mods/mod_headers.so
LoadModule rewrite_module $mods/mod_rewrite.so
$user
StartServers 4
ServerLimit 4
ThreadLimit 64
ThreadsPerChild 64
MaxRequestWorkers 256
MinSpareThreads 256
MaxSpareThreads 256
KeepAlive On
MaxKeepAliveRequests 0
KeepAliveTimeout 60
DocumentRoot "$1/htdocs"
<Directory />
  AllowOverride None
  Require all denied
</Directory>
<Directory "$1/htdocs">
  Options FollowSymLinks
  AllowOverride $override
  Require all granted
</Directory>
<LocationMatch "^/api/v\d+/">
  Header always set X-Section api
</LocationMatch>
<LocationMatch "^/(?:blog|docs)/">
  Header always set X-Section content
</LocationMatch>
<LocationMatch "(?i)^/shop/">
  Header always set X-Section shop
</LocationMatch>
<LocationMatch "(?i)\.(?:css|js|png|jpe?g|gif|webp|svg|woff2?)$">
  Header always set X-Section static
</LocationMatch>
<LocationMatch "^/auth/(?:oauth2/)?">
  Header always set X-Section auth
</LocationMatch>
<LocationMatch "^/(?:admin|wp-)">
  Header always set X-Section admin
</LocationMatch>
<LocationMatch "^/(?<lang>[a-z]{2})(?:-[A-Z]{2})?/">
  Header always set X-Section i18n
</LocationMatch>
<LocationMatch "^/(?:healthz|readyz|metrics)$">
  Header always set X-Section ops
</LocationMatch>
<LocationMatch "^/files/(?<bucket>[^/]+)/">
  Header always set X-Section files
</LocationMatch>
<LocationMatch "^/r/(\d+|none)\.txt$">
  Header always set X-Internal yes
</LocationMatch>
CONF
    [ "$2" = htaccess ] || { echo "RewriteEngine On"; rules server "$1/htdocs/r"; }
  } > "$1/httpd.conf"
  # The children run as nobody when httpd starts as root.
  chmod -R a+rX "$1"
}

# start LIB DIR: start httpd on LIB and wait until it answers. stop DIR:
# stop it and wait until it is gone.
start() {
  on "$1" "$run" -f "$2/httpd.conf" < /dev/null ||
    { cat "$2/error.log" >&2; die "apache2: start on $1 failed"; }
  n=0
  until curl -s -o /dev/null "http://127.0.0.1:$port/healthz"; do
    n=$((n + 1))
    [ "$n" -lt 100 ] || { cat "$2/error.log" >&2; die "apache2: no answer on $1"; }
    sleep 0.1
  done
}
stop() {
  pid=$(cat "$1/httpd.pid")
  kill -TERM "$pid"
  n=0
  while kill -0 "$pid" 2> /dev/null; do
    n=$((n + 1))
    [ "$n" -lt 200 ] || die "apache2: pid $pid did not stop"
    sleep 0.1
  done
}

# mapped LIB: every running httpd process maps LIB's libpcre2-8 and no other.
mapped() {
  libs='' procs=0
  for p in /proc/[0-9]*; do
    [ "$(cat "$p/comm" 2> /dev/null)" = httpd ] || continue
    procs=$((procs + 1))
    libs="$libs
$(grep -o '/[^ ]*libpcre2-8\.so[^ ]*' "$p/maps" 2> /dev/null | sort -u)"
  done
  libs=$(echo "$libs" | sed '/^$/d' | sort -u)
  [ "$procs" -ge 2 ] || die "apache2: $procs httpd processes, want a parent and children"
  case $libs in
    "" | *"
"*) die "apache2: httpd on $1 maps ${libs:-no libpcre2-8}" ;;
    "$CG_PCRE2_LIB"/*) [ "$1" = cg-pcre2 ] || die "apache2: httpd on $1 maps $libs" ;;
    *) [ "$1" = pcre2 ] || die "apache2: httpd on $1 maps $libs" ;;
  esac
  echo "apache2: $procs httpd processes on $1 map $libs"
}

nroutes=$(grep -c '^RewriteRule' "$CB_DIR/apache2/rules.txt")
for c in rewrite htaccess; do
  d=$CB_WORK/out/apache2/$c
  conf "$d" "$c"
  # The answers: each path, its body and its X-Section, on each library.
  for l in pcre2 cg-pcre2; do
    start "$l" "$d"
    while read -r p; do
      printf '%s %s\n' "$p" "$(curl -sg --path-as-is -w ' section=%header{x-section}' \
        "http://127.0.0.1:$port$p" < /dev/null)"
    done < "$CB_DIR/apache2/paths.txt" > "$d/answers.$l"
    mapped "$l"
    stop "$d"
  done
  same apache2 "$c" "$d/answers.pcre2" "$d/answers.cg-pcre2"
  # paths.txt reaches every route.
  hit=$(sed -n 's/.* route=\([0-9][0-9]*\) section=.*$/\1/p' "$d/answers.pcre2" |
    sort -u | wc -l | tr -d ' ')
  [ "$hit" = "$nroutes" ] || {
    head -n 5 "$d/answers.pcre2" "$d/error.log" >&2
    die "apache2: paths.txt reaches $hit of the $nroutes routes ($d/answers.pcre2)"
  }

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
        -- "$CB_DIR/apache2/paths.txt" > "$d/wrk.$l.$i" 2>&1 ||
        { cat "$d/wrk.$l.$i"; die "apache2: wrk failed on $l"; }
      # Peak RSS of the server and its workers, before they stop.
      hwm "$(cat "$d/httpd.pid")" >> "$d/rss.$l"
      stop "$d"
      if grep -q 'Socket errors\|Non-2xx' "$d/wrk.$l.$i"; then
        echo "apache2: $l run $i: $(grep 'Socket errors\|Non-2xx' "$d/wrk.$l.$i" | paste -sd ' ' -)"
      fi
      rps=$(sed -n 's/^Requests\/sec: *//p' "$d/wrk.$l.$i")
      [ -n "$rps" ] || { cat "$d/wrk.$l.$i"; die "apache2: no Requests/sec from wrk"; }
      echo "$rps" >> "$d/rps.$l"
    done
  done
  report apache2 "$c" req/s "$(median < "$d/rps.pcre2")" "$(median < "$d/rps.cg-pcre2")" \
    "$nroutes routes, $(summary "$d/answers.pcre2")" \
    "$d/rps.pcre2" "$d/rps.cg-pcre2" "$d/rss.pcre2" "$d/rss.cg-pcre2"
done
