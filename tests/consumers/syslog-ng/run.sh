#!/bin/sh
# tests/consumers/syslog-ng/run.sh: syslog-ng's regex paths on cg-pcre2
# (README.md). syslog-ng's own unit tests need criterion, which Wolfi does
# not package, so this is a differential: syslog-ng is built from the
# release Wolfi ships against Wolfi's pcre2-dev, and each case in
# cases.txt (filters with match(), rewrite subst(), regexp-parser(),
# store-matches and named groups, invalid regexes) runs twice, on the
# system libpcre2-8 and on cg-pcre2: `syslog-ng --syntax-only` on the case's
# configuration, then syslog-ng itself reading messages.txt from its stdin
# source (which exits at the end of its input) and writing what the log
# path lets through to a file. Any difference in that file, in the output
# or in an exit status is a failing id (<case>).
set -eu

version=4.12.0
sha256=03a03d19ac203dca53c7ec79a7005c8a850665a95ff4cd0f1e7bb4c497c64d46
here=$CG_PCRE2_ROOT/tests/consumers/syslog-ng
jobs=$(nproc 2> /dev/null || echo 4)

failed() {
  echo "not ok $1: $2"
  echo "$1" >> "$CG_PCRE2_FAILURES"
}

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://github.com/syslog-ng/syslog-ng/releases/download/syslog-ng-$version/syslog-ng-$version.tar.gz" \
  "$sha256")
tar -xzf "$tarball"
src=$CG_PCRE2_WORK/syslog-ng-$version
inst=$CG_PCRE2_WORK/inst

# Wolfi's syslog-ng.yaml configure line, without the modules no case here
# loads (amqp, geoip, http, redis, sql, stomp, ...; Wolfi turns them on)
# and without the unit tests (criterion). The core, which holds the PCRE2
# code (lib/logmatcher.c), is the same; ivykis and json-c are Wolfi's
# (--with-ivykis=system, --with-jsonc=system), as in Wolfi's build.
echo "configure syslog-ng $version"
cd "$src"
./configure --prefix="$inst" --with-ivykis=system --disable-tests \
  --disable-manpages --disable-python --disable-python-modules \
  --disable-java --disable-java-modules --disable-mongodb --disable-amqp \
  --disable-stomp --disable-redis --disable-http --disable-sql \
  --disable-riemann --disable-smtp --disable-mqtt --disable-grpc \
  --disable-cloud-auth --disable-systemd --disable-geoip2 --disable-kafka \
  --disable-afsnmp --disable-ebpf --disable-linux-caps --with-jsonc=system \
  --disable-example-modules --disable-native --disable-cpp \
  > ../configure.log 2>&1 || { tail -n 40 ../configure.log; exit 1; }
echo "build syslog-ng $version (-j$jobs)"
start=$(date +%s)
{ make -j"$jobs" && make install; } > ../build.log 2>&1 || { tail -n 40 ../build.log; exit 1; }
echo "built in $(($(date +%s) - start))s"
cd "$CG_PCRE2_WORK"
syslogng=$inst/sbin/syslog-ng
readelf -d "$inst/lib/libsyslog-ng.so" | grep -q 'NEEDED.*libpcre2-8\.so\.0' ||
  { echo "run.sh: libsyslog-ng.so is not linked against libpcre2-8.so.0" >&2; exit 1; }

# conf ID STATEMENTS TEMPLATE: the configuration of one case, in ID.conf.
conf() {
  cat > "$1.conf" << CONF
@version: ${version%.*}
options { stats(level(0)); };
source s_in { stdin(flags(no-parse)); };
destination d_out { file("$CG_PCRE2_WORK/out/current" template("$3\n")); };
log { source(s_in); $2 destination(d_out); };
CONF
}

# run ID LIB: --syntax-only and then the pipeline for case ID on LIB
# (system or cg-pcre2), into out/ID.LIB (what the destination wrote) and
# out/ID.LIB.log (the output and the exit statuses).
run() {
  id=$1 name=$2
  case $name in system) lib= ;; *) lib=$CG_PCRE2_LIB ;; esac
  log=out/$id.$name.log
  rm -f out/current "out/$id.$name" "$log"
  set -- -f "$id.conf" --persist-file="$CG_PCRE2_WORK/state/$id.persist" \
    --pidfile="$CG_PCRE2_WORK/state/$id.pid" --control="$CG_PCRE2_WORK/state/$id.ctl"
  rc=0
  LD_LIBRARY_PATH=$lib "$syslogng" "$@" --syntax-only \
    > "$log.run" 2>&1 < /dev/null || rc=$?
  echo "syntax-only: exit $rc" >> "$log.run"
  sed 's/^\[[0-9T:.+-]*\] //' "$log.run" > "$log"
  # The stdin source ends syslog-ng at the end of the input. It reads a
  # pipe: ivykis cannot poll a regular file. The timeout only guards
  # against a hang.
  rc=0
  cat "$here/messages.txt" | LD_LIBRARY_PATH=$lib timeout 60 \
    "$syslogng" "$@" -F --no-caps > "$log.run" 2>&1 || rc=$?
  echo "run: exit $rc" >> "$log.run"
  # syslog-ng's own messages start with a timestamp.
  sed 's/^\[[0-9T:.+-]*\] //' "$log.run" >> "$log"
  rm -f "$log.run"
  if [ -f out/current ]; then mv out/current "out/$id.$name"; else : > "out/$id.$name"; fi
}

mkdir -p out state

# The proof the harness requires: syslog-ng initialized cg-pcre2's library.
conf proof "filter { match('a' value('MESSAGE')); };" "\$MSG"
sh "$CG_PCRE2_HARNESS" loaded "$syslogng" -f "$CG_PCRE2_WORK/proof.conf" --syntax-only
LD_LIBRARY_PATH=$CG_PCRE2_LIB "$syslogng" --version | head -n 3

# A smoke check of the pipeline itself: a pass-through case must copy
# every message, or the cases below compare nothing.
conf all '' "\$MSG"
run all system
want=$(wc -l < "$here/messages.txt" | tr -d ' ')
got=$(wc -l < out/all.system | tr -d ' ')
[ "$got" = "$want" ] || {
  cat out/all.system.log
  echo "run.sh: the pass-through case wrote $got of $want messages" >&2
  exit 1
}

ncase=0
while IFS="$(printf '\t')" read -r id stmts tmpl; do
  case $id in '' | '#'*) continue ;; esac
  ncase=$((ncase + 1))
  conf "$id" "$stmts" "${tmpl:-\$MSG}"
  run "$id" system
  run "$id" cg-pcre2
  if cmp -s "out/$id.system" "out/$id.cg-pcre2" && cmp -s "out/$id.system.log" "out/$id.cg-pcre2.log"; then
    echo "ok $id ($(wc -l < "out/$id.system" | tr -d ' ') messages, $(tail -n 1 "out/$id.system.log"))"
  else
    failed "$id" "syslog-ng's output differs from the system libpcre2-8's"
    diff "out/$id.system" "out/$id.cg-pcre2" | head -n 10 | sed 's/^/    /' || true
    diff "out/$id.system.log" "out/$id.cg-pcre2.log" | head -n 10 | sed 's/^/    /' || true
  fi
done < "$here/cases.txt"
echo "cases: $ncase"
[ "$ncase" -ge 40 ] || { echo "run.sh: only $ncase cases ran" >&2; exit 1; }
