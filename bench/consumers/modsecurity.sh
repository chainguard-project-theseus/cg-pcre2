#!/bin/sh
# bench/consumers/modsecurity.sh: Wolfi's libmodsecurity (modsecurity,
# linked against libpcre2-8; every @rx is JIT-compiled where it can be)
# running the OWASP Core Rule Set as Wolfi ships it (owasp-modsecurity-crs-4,
# its default paranoia level 1) on ModSecurity's recommended configuration
# (modsecurity-config) with the rule engine on. Wolfi packages no nginx
# connector module, so modsecurity/driver.c, built here against the
# packaged library, drives each request through a transaction as a
# connector would. Two cases of $n requests from modsecurity/genreq.awk:
# `benign` (shop traffic) and `attacks` (the same with injection payloads).
# The output is each request's status and the ids of the rules that
# logged. Run by run.sh (README.md); lib.sh does the measuring.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"

n=3000
lib=/usr/lib/libmodsecurity.so.3
crs=/etc/nginx/owasp-modsecurity-crs
readelf -d "$lib" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  die "modsecurity: $lib is not linked against libpcre2-8.so.0"

m=$CB_WORK/modsecurity
mkdir -p "$m"
driver=$m/driver
cc -O2 -Wall -o "$driver" "$CB_DIR/modsecurity/driver.c" -lmodsecurity ||
  die "modsecurity: the driver does not build"

# ModSecurity's recommended configuration, as Wolfi ships it, then the CRS
# as Wolfi's nginx include loads it. Blocking on; no audit log to write.
cat > "$m/modsecurity.conf" << CONF
Include /etc/modsecurity/modsecurity.conf-recommended
SecRuleEngine On
SecAuditEngine Off
Include $crs/nginx-modsecurity.conf
CONF
: > "$m/none.txt"
prove "$driver" "$m/modsecurity.conf" "$m/none.txt"
owner() { apk info -W "$1" 2> /dev/null | sed -n 's/.* is owned by //p'; }
echo "modsecurity: $(owner "$lib"), $(owner "$crs/crs-setup.conf")"

for c in benign attacks; do
  awk -v kind="$c" -v n="$n" -f "$CB_DIR/modsecurity/genreq.awk" > "$m/$c.txt"
  measure modsecurity "$c" "$driver" "$m/modsecurity.conf" "$m/$c.txt"
  # The attacks are detected: most of them get CRS's 403.
  if [ "$c" = attacks ]; then
    blocked=$(grep -c '^[0-9]* 403 ' "$CB_WORK/out/modsecurity/$c.pcre2" || true)
    [ $((blocked * 2)) -ge "$n" ] ||
      die "modsecurity: only $blocked of $n attacks were blocked"
    echo "modsecurity: $blocked of $n attacks blocked"
  fi
done
