#!/bin/sh
# tests/consumers/postfix/run.sh: postfix's pcre: tables on cg-pcre2
# (README.md). Builds postfix from the release Wolfi ships with
# CCARGS=-DHAS_PCRE=2 against Wolfi's pcre2-dev, then:
#
#   util:TEST   postfix's own dict_pcre unit tests (src/util `make
#               dict_pcre_tests`: dict_pcre_test, miss_endif_pcre_test,
#               dict_pcre_file_test, dict_inline_pcre_test), each output
#               compared with its .ref by the test itself, on the system
#               libpcre2-8 (the baseline, for the log) and on cg-pcre2's;
#   postmap:ID  a differential: keys.txt looked up in table.pcre with
#               `postmap -q`, once per library; a key whose output,
#               warnings or exit status differ fails, as
#               postmap:ID:SYSTEM>CG-PCRE2 (each output's cksum CRC).
set -eu

# Wolfi postfix-3.11.7 builds the v3.11.7 tag of github.com/vdukhovni/postfix
# at this commit.
version=3.11.7
commit=2324a9e97a727bf95690c9fb8fdca0f52301940e
sha256=86165c75954251c09026bb6a411aed3c82aefb231869909919a84d029f4f6f21
here=$(cd "$(dirname "$0")" && pwd)
jobs=$(nproc 2>/dev/null || echo 4)
tab=$(printf '\t')
util_tests="dict_pcre_test miss_endif_pcre_test dict_pcre_file_test dict_inline_pcre_test"

tarball=$(sh "$CG_PCRE2_HARNESS" fetch \
  "https://codeload.github.com/vdukhovni/postfix/tar.gz/$commit" "$sha256" \
  "postfix-$commit.tar.gz")
tar -xzf "$tarball"
cd "postfix-$commit/postfix"

# Wolfi's PCRE2 settings (-DHAS_PCRE=2, pcre2-config, -std=gnu17). Wolfi
# builds the maps as dlopen()ed plugins (dynamicmaps=yes shared=yes); this
# build links them in, which runs the same dict_pcre.c without needing an
# installed dynamicmaps.cf. No Berkeley DB, as in Wolfi; texthash
# defaults, as nothing here needs an indexed table.
echo "build postfix $version"
make makefiles \
  CCARGS="-DHAS_PCRE=2 $(pcre2-config --cflags) -DNO_DB -DNO_NIS -DNO_NISPLUS -std=gnu17" \
  AUXLIBS_PCRE="$(pcre2-config --libs8)" \
  default_database_type=texthash default_cache_db_type=texthash \
  > ../makefiles.log 2>&1 || { tail -n 30 ../makefiles.log; exit 1; }
make -j"$jobs" > ../build.log 2>&1 || { tail -n 40 ../build.log; exit 1; }
postmap=$PWD/bin/postmap
[ -x "$postmap" ] || { echo "no bin/postmap after make"; exit 1; }

# postmap reads main.cf, whose mail_owner, setgid_group and default_privs
# must be existing, distinct, unprivileged users and groups.
cf=$CG_PCRE2_WORK/conf
mkdir -p "$cf"
for u in mail nobody; do
  id "$u" > /dev/null 2>&1 || { echo "no user $u for main.cf"; exit 1; }
done
grep -q '^nogroup:' /etc/group || { echo "no group nogroup for main.cf"; exit 1; }
printf 'mail_owner = mail\nsetgid_group = nogroup\ndefault_privs = nobody\n' \
  > "$cf/main.cf"
table=$CG_PCRE2_WORK/table.pcre
cp "$here/table.pcre" "$table"

# The proof the harness requires: postmap initialized cg-pcre2's library.
sh "$CG_PCRE2_HARNESS" loaded "$postmap" -c "$cf" -q postmaster@example.org "pcre:$table"

# postfix's dict_pcre tests. The .ref files expect the maps to belong to
# an unprivileged user ("owner=untrusted"), so as root they get one.
cd src/util
[ "$(id -u)" != 0 ] ||
  chown 65534 dict_pcre.map dict_pcre_file.map miss_endif_re.map
# util LIB: run each test with LIB first on the library path; print its
# result, and the ids of the failing ones on stdout's last line.
util() {
  failed=
  for t in $util_tests; do
    if make SHLIB_ENV="LD_LIBRARY_PATH=$1" "$t" > "$CG_PCRE2_WORK/$t.log" 2>&1; then
      echo "  ok util:$t" >&2
    else
      echo "  not ok util:$t" >&2
      sed 's/^/    /' "$CG_PCRE2_WORK/$t.log" | tail -n 20 >&2
      failed="$failed util:$t"
    fi
  done
  echo "$failed"
}
echo "== dict_pcre tests on the system libpcre2-8"
baseline=$(util "")
echo "baseline failures (system libpcre2-8):$baseline"
echo "== dict_pcre tests on cg-pcre2"
for id in $(util "$CG_PCRE2_LIB"); do
  echo "$id" >> "$CG_PCRE2_FAILURES"
done
cd ../..

# The postmap differential: one output file per key and library.
# lookups DIR LIB
lookups() {
  mkdir -p "$1"
  grep -v -e '^#' -e '^$' "$here/keys.txt" > "$CG_PCRE2_WORK/keys"
  while IFS=$tab read -r id key <&3; do
    rc=0
    LD_LIBRARY_PATH=$2 "$postmap" -c "$cf" -q "$key" "pcre:$table" \
      > "$1/$id" 2>&1 < /dev/null || rc=$?
    echo "exit $rc" >> "$1/$id"
  done 3< "$CG_PCRE2_WORK/keys"
}
lookups "$CG_PCRE2_WORK/postmap/system" ""
lookups "$CG_PCRE2_WORK/postmap/cg-pcre2" "$CG_PCRE2_LIB"

# Known answers, so that a broken table or configuration cannot pass by
# failing the same way twice.
sys=$CG_PCRE2_WORK/postmap/system
check() {
  grep -qF -- "$2" "$sys/$1" ||
    { echo "system run: $1 lacks '$2':"; cat "$sys/$1"; exit 1; }
}
check plus-address 'bob@example.net tag=lists'
check user-number 'user number 42'
check lowercase-mixed 'unusual tld'
check postmaster 'missing closing parenthesis'

# crc FILE: FILE's cksum CRC, with the work directory written as WORK.
crc() {
  sed "s|$CG_PCRE2_WORK|WORK|g" "$1" | cksum | cut -d' ' -f1
}
n=0 nd=0
for p in "$sys"/*; do
  f=${p##*/}
  n=$((n + 1))
  echo "postmap:$f: $(grep -v -e '^postmap: warning: .*line [678]: error in regex' \
    -e '^exit 0$' "$CG_PCRE2_WORK/postmap/cg-pcre2/$f" | paste -sd ' ' -)"
  if ! cmp -s "$sys/$f" "$CG_PCRE2_WORK/postmap/cg-pcre2/$f"; then
    nd=$((nd + 1))
    echo "not ok postmap:$f"
    diff -u "$sys/$f" "$CG_PCRE2_WORK/postmap/cg-pcre2/$f" | sed -n '3,30s/^/  /p' || true
    # The id carries both answers, each output's CRC (cksum, warnings and
    # the "exit N" line included, the work directory in the table's path
    # as WORK), so an expected-failures.txt line pins the pair, not just
    # the id (#1452, as rspamd's limits ids, #1416).
    echo "postmap:$f:$(crc "$sys/$f")>$(crc "$CG_PCRE2_WORK/postmap/cg-pcre2/$f")" >> "$CG_PCRE2_FAILURES"
  fi
done
[ "$n" -ge 20 ] || { echo "only $n keys ran"; exit 1; }
echo "postmap: $n keys, $nd differ between the system libpcre2-8 and cg-pcre2"
