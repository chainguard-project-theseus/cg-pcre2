#!/bin/sh
# tests/consumers/systemd/run.sh: systemd's PCRE2 use on cg-pcre2 (README.md),
# with Wolfi's prebuilt systemd. systemd has no DT_NEEDED on libpcre2-8: it
# dlopens libpcre2-8.so.0 and dlsyms seven _8 names. This is a
# differential: a journal file built from messages.txt with
# systemd-journal-remote, then journalctl --grep with each pattern in
# patterns.txt, once on the system libpcre2-8 and once on cg-pcre2's; every
# difference in output or exit status is a failing id
# (grep.<id>:SYSTEM>CG-PCRE2, each output's cksum CRC). A C
# probe does what systemd's dlopen_pcre2() does and must resolve all seven
# names, without a version, from cg-pcre2's library (dlsym.<name>).
set -eu

here=$CG_PCRE2_ROOT/tests/consumers/systemd
journalctl=/usr/bin/journalctl
remote=/usr/lib/systemd/systemd-journal-remote
shared=$(ls /usr/lib/systemd/libsystemd-shared-*.so)

failed() {
  echo "not ok $1: $2"
  echo "$1" >> "$CG_PCRE2_FAILURES"
}

journalctl_version=$($journalctl --version | head -n 1)
echo "$journalctl_version"
# The dependency is a dlopen only: neither journalctl nor the shared
# library it uses names libpcre2-8 in DT_NEEDED.
for f in $journalctl $shared; do
  if readelf -d "$f" | grep -q 'NEEDED.*libpcre2'; then
    echo "run.sh: $f has a DT_NEEDED on libpcre2; expected a dlopen" >&2
    exit 1
  fi
done

# ---------------------------------------------------------- dlsym probe
cc -o probe "$here/probe.c"
echo "== probe on the system libpcre2-8"
./probe | sed 's/^/  /'
echo "== probe on cg-pcre2"
rc=0
LD_LIBRARY_PATH=$CG_PCRE2_LIB ./probe > probe.out || rc=$?
sed 's/^/  /' probe.out
while read -r name obj; do
  case $obj in
    "$CG_PCRE2_LIB"/libpcre2-8.so*) echo "ok dlsym.$name" ;;
    *) failed "dlsym.$name" "resolved to $obj, not cg-pcre2's library" ;;
  esac
done < probe.out
[ "$rc" = 0 ] || [ -s "$CG_PCRE2_FAILURES" ] ||
  failed dlsym "the probe exited $rc"

# ---------------------------------------------------------- the journal
# le64 N: N as 8 little-endian bytes (the binary export field length).
le64() {
  n=$1 i=0
  while [ "$i" -lt 8 ]; do
    # shellcheck disable=SC2059 # the format is the octal escape
    printf "\\$(printf %03o $((n % 256)))"
    n=$((n / 256)) i=$((i + 1))
  done
}
i=0
: > journal.export
grep -v '^#' "$here/messages.txt" | while IFS="$(printf '\t')" read -r prio msg; do
  i=$((i + 1))
  printf '%b' "$msg" > msg.bin
  {
    printf '__REALTIME_TIMESTAMP=%d\n' $((1792000000000000 + i * 1000000))
    printf '__MONOTONIC_TIMESTAMP=%d\n' $((i * 1000000))
    printf '_BOOT_ID=5c3e1b2d4a6f48b9a0c1d2e3f4a5b6c7\n'
    printf '_HOSTNAME=cg-pcre2\nSYSLOG_IDENTIFIER=consumer\nPRIORITY=%s\n' "$prio"
    size=$(wc -c < msg.bin)
    # The binary form refuses an empty value; the text form takes it.
    if [ "$size" = 0 ]; then
      printf 'MESSAGE=\n'
    else
      printf 'MESSAGE\n'
      le64 "$size"
      cat msg.bin
      printf '\n'
    fi
    printf '\n'
  } >> journal.export
done
mkdir -p journal
$remote --output="$CG_PCRE2_WORK/journal/test.journal" --split-mode=none journal.export
j=$CG_PCRE2_WORK/journal/test.journal
n=$($journalctl --file="$j" --no-pager -o cat | wc -l)
echo "journal: $j ($n lines)"

# jctl LIB ARG...: journalctl on the test journal with LD_LIBRARY_PATH=LIB
# (empty: the system libpcre2-8), its stdout and stderr and exit status
# on stdout. SYSTEMD_COLORS=16 turns on the match highlighting, which
# shows the match offsets journalctl takes from the ovector.
jctl() {
  lib=$1
  shift
  rc=0
  LD_LIBRARY_PATH=$lib SYSTEMD_COLORS=16 TZ=UTC LC_ALL=C.UTF-8 \
    $journalctl --file="$j" --no-pager -o short-iso --utc "$@" 2>&1 || rc=$?
  echo "exit $rc"
}

# The proofs the harness requires: journalctl initialized cg-pcre2's library,
# and it got there by dlopen (LD_DEBUG=files names the loader).
sh "$CG_PCRE2_HARNESS" loaded $journalctl --file="$j" --no-pager --grep=hello
ld=$CG_PCRE2_WORK/ld
mkdir -p "$ld"
LD_DEBUG=files LD_DEBUG_OUTPUT=$ld/ld LD_LIBRARY_PATH=$CG_PCRE2_LIB \
  $journalctl --file="$j" --no-pager --grep=hello > /dev/null 2>&1 || true
dl=$(cat "$ld"/ld.* | grep 'file=libpcre2-8\.so\.0 .*dynamically loaded by' | sed 's/^[[:space:]]*[0-9]*:[[:space:]]*//' | head -n 1)
[ -n "$dl" ] || { echo "run.sh: journalctl did not dlopen libpcre2-8.so.0" >&2; exit 1; }
echo "dlopen: $dl"
cat "$ld"/ld.* | grep -q "calling init: $CG_PCRE2_LIB/libpcre2-8\.so\.0" ||
  { echo "run.sh: the dlopened libpcre2-8.so.0 is not cg-pcre2's" >&2; exit 1; }

# ---------------------------------------------------------- the patterns
npat=0 ndiff=0
mkdir -p out
while IFS="$(printf '\t')" read -r id case pat; do
  case $id in '' | '#'*) continue ;; esac
  case $id in bytes-*) pat=$(printf '%b' "$pat") ;; esac
  case $case in
    auto) set -- ;;
    yes | no) set -- "--case-sensitive=$case" ;;
    *) echo "run.sh: $id: bad CASE '$case'" >&2; exit 1 ;;
  esac
  npat=$((npat + 1))
  jctl "" "$@" --grep="$pat" > "out/$id.system"
  jctl "$CG_PCRE2_LIB" "$@" --grep="$pat" > "out/$id.cg-pcre2"
  if cmp -s "out/$id.system" "out/$id.cg-pcre2"; then
    echo "ok grep.$id ($(grep -c . "out/$id.system") lines, $(tail -n 1 "out/$id.system"))"
  else
    ndiff=$((ndiff + 1))
    # The id carries both answers, each output's CRC (cksum, the "exit N"
    # line included), so an expected-failures.txt line pins the pair, not
    # just the id (#1452, as rspamd's limits ids, #1416).
    failed "grep.$id:$(cksum < "out/$id.system" | cut -d' ' -f1)>$(cksum < "out/$id.cg-pcre2" | cut -d' ' -f1)" \
      "journalctl --grep differs from the system libpcre2-8"
    diff "out/$id.system" "out/$id.cg-pcre2" | head -n 20 | sed 's/^/    /' || true
  fi
done < "$here/patterns.txt"
echo "patterns: $npat, differing: $ndiff"
[ "$npat" -ge 50 ] || { echo "run.sh: only $npat patterns ran" >&2; exit 1; }
