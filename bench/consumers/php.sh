#!/bin/sh
# bench/consumers/php.sh: Wolfi's php (php-8.5, linked against
# libpcre2-8, pcre.jit on) running php/bench.php, one process per case:
# preg_match validation, preg_replace_callback templating, preg_split
# tokenizing, a 50-route router, and a compile-heavy case whose distinct
# patterns defeat PHP's pattern cache. `php -n`: no php.ini, PHP's
# defaults. Run by run.sh (README.md); lib.sh does the measuring.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"

php=/usr/bin/php
readelf -d "$php" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  die "php: $php is not linked against libpcre2-8.so.0"
prove "$php" -n -r 'preg_match("/a/", "a");'
echo "php: $("$php" -n -v | head -n 1), pcre.jit=$("$php" -n -r 'echo ini_get("pcre.jit");')"
echo "php: PCRE_VERSION on cg-pcre2: $(on cg-pcre2 "$php" -n -r 'echo PCRE_VERSION;')"

for c in match replace-callback split route compile; do
  measure php "$c" "$php" -n "$CB_DIR/php/bench.php" "$c"
done
