#!/bin/sh
# bench/consumers/systemd.sh: Wolfi's journalctl (systemd) with --grep
# over a generated journal of 1,000,000 entries (systemd/genjournal.awk,
# a fixed seed), which systemd-journal-remote writes as the correctness
# harness does. One case per line of systemd/patterns.txt. journalctl
# dlopens libpcre2-8.so.0 (no DT_NEEDED) and matches each entry's MESSAGE.
# Run by run.sh (README.md); lib.sh does the measuring.
set -eu
# shellcheck source=bench/consumers/lib.sh
. "$(dirname "$0")/lib.sh"

entries=1000000
journalctl=/usr/bin/journalctl
remote=/usr/lib/systemd/systemd-journal-remote
shared=$(ls /usr/lib/systemd/libsystemd-shared-*.so)
for f in $journalctl $shared; do
  if readelf -d "$f" | grep -q 'NEEDED.*libpcre2'; then
    die "systemd: $f has a DT_NEEDED on libpcre2; expected a dlopen"
  fi
done

# The journal, generated once. journal-remote rotates as the file fills,
# so journalctl reads the whole directory.
j=$CB_WORK/systemd-journal-$entries
if [ ! -f "$j/.made" ]; then
  echo "systemd: generating a journal of $entries entries"
  rm -rf "$j"
  mkdir -p "$j"
  awk -v n="$entries" -f "$CB_DIR/systemd/genjournal.awk" > "$j.export"
  "$remote" --output="$j/bench.journal" --split-mode=none "$j.export" 2>&1 | tail -n 1
  rm -f "$j.export"
  touch "$j/.made"
fi
n=$("$journalctl" --directory="$j" --no-pager -o cat | wc -l)
[ "$n" = "$entries" ] || die "systemd: the journal has $n entries, want $entries"
echo "systemd: $j, $n entries, $(du -sh "$j" | cut -f1); $("$journalctl" --version | head -n 1)"

# prove sees the dlopen too (LD_DEBUG=libs). Also show who loaded it.
prove "$journalctl" --directory="$j" --no-pager -n 1 --grep=x
ld=$(mktemp -d)
env LD_DEBUG=files LD_DEBUG_OUTPUT="$ld/ld" LD_LIBRARY_PATH="$CG_PCRE2_LIB" \
  "$journalctl" --directory="$j" --no-pager -n 1 --grep=x > /dev/null 2>&1 || true
dl=$(cat "$ld"/ld.* | grep 'file=libpcre2-8\.so\.0 .*dynamically loaded by' | head -n 1 |
  sed 's/^[[:space:]]*[0-9]*:[[:space:]]*//')
rm -rf "$ld"
[ -n "$dl" ] || die "systemd: journalctl did not dlopen libpcre2-8.so.0"
echo "systemd: $dl"

tab=$(printf '\t')
sed -e '/^#/d' -e '/^$/d' "$CB_DIR/systemd/patterns.txt" |
  while IFS=$tab read -r name pattern; do
    measure systemd "$name" env TZ=UTC LC_ALL=C.UTF-8 "$journalctl" --directory="$j" \
      --no-pager -o short-iso --utc --grep="$pattern"
  done
