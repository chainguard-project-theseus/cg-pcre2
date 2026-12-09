#!/bin/sh
# tests/consumers/tshark/run.sh: Wolfi's prebuilt tshark on cg-pcre2
# (README.md). In the tshark-4.4 APK (installed through `packages`) only
# libwsutil links libpcre2-8.so.0; since the LTO rebuild (4.4.19-r1)
# neither tshark, libwireshark nor dumpcap does. The test: `tshark -v` loads
# cg-pcre2, exits 0 and prints cg-pcre2's version string as its runtime PCRE2, and
# display filters using `matches` (compiled and matched through libwsutil's
# ws_regex_*) select the same frames of a small capture on cg-pcre2 as on the
# system libpcre2-8. dumpcap -v is tested only when dumpcap still links
# libpcre2-8. Test ids: dumpcap-v, tshark-v and tshark-matches-<case>.
set -eu

[ -x /usr/bin/tshark ] || { echo "no /usr/bin/tshark"; exit 1; }
[ -x /usr/bin/text2pcap ] || { echo "no /usr/bin/text2pcap"; exit 1; }

# What links libpcre2-8 today, for the log. tshark must reach it through
# one of its libraries; dumpcap is optional.
needs_pcre() { readelf -d "$1" 2>/dev/null | grep -q 'NEEDED.*libpcre2-8\.so\.0'; }
for f in /usr/bin/dumpcap /usr/bin/tshark /usr/lib/libwireshark.so.* /usr/lib/libwsutil.so.*; do
  [ -f "$f" ] && [ ! -L "$f" ] || continue
  if needs_pcre "$f"; then echo "readelf: $f NEEDED libpcre2-8.so.0"; else echo "readelf: $f (no libpcre2-8)"; fi
done
LD_LIBRARY_PATH='' LD_TRACE_LOADED_OBJECTS=1 /usr/bin/tshark | grep -q 'libpcre2-8\.so\.0' ||
  { echo "/usr/bin/tshark does not load libpcre2-8.so.0, not even through its libraries"; exit 1; }
bins=tshark
if [ -x /usr/bin/dumpcap ] && needs_pcre /usr/bin/dumpcap; then
  bins="dumpcap tshark"
else
  echo "skip dumpcap-v: /usr/bin/dumpcap does not link libpcre2-8.so.0"
fi

# The proof the harness requires: each initialized cg-pcre2's library.
for b in $bins; do
  sh "$CG_PCRE2_HARNESS" loaded "/usr/bin/$b" -v
done

failed() {
  echo "not ok $1: $2"
  echo "$1" >> "$CG_PCRE2_FAILURES"
}

# Each -v once on the system libpcre2-8 (for the log) and once on cg-pcre2.
for b in $bins; do
  rc=0
  LD_LIBRARY_PATH='' "/usr/bin/$b" -v > "$b.system.out" 2>&1 || rc=$?
  echo "$b -v on the system libpcre2-8: exit $rc"
  rc=0
  LD_LIBRARY_PATH=$CG_PCRE2_LIB "/usr/bin/$b" -v > "$b.cg-pcre2.out" 2>&1 || rc=$?
  grep -E "^(TShark|Dumpcap) " "$b.cg-pcre2.out" || true
  grep -i 'pcre' "$b.cg-pcre2.out" | sed 's/^/  /' || true
  if [ "$rc" != 0 ]; then
    failed "$b-v" "exited $rc on cg-pcre2"
    continue
  fi
  # tshark -v names the PCRE2 it runs on ("with PCRE2 10.49 ... (cg)"),
  # wrapped across lines; dumpcap -v prints no runtime versions.
  if [ "$b" = tshark ] && ! tr '\n' ' ' < "$b.cg-pcre2.out" | grep -q 'with PCRE2 [^,]*(cg)'; then
    failed "$b-v" "does not print cg-pcre2's version string"
    continue
  fi
  echo "ok $b-v"
done

# The capture: packets.txt's three payloads (an HTTP request, "Hello World
# from cg-pcre2", "user=alice id=4711") as UDP frames 1 to 3.
text2pcap -q -u 40000,7 "$CG_PCRE2_ROOT/tests/consumers/tshark/packets.txt" capture.pcap

# Each case: id, the frames it must select, the display filter. Wireshark's
# `matches` is caseless unless the pattern says (?-i).
export HOME="$CG_PCRE2_WORK"
# frames LIBDIR TAG: the frame numbers $filter selects, on one line;
# tshark's stderr goes to $id.TAG.err, and its exit status is returned.
frames() {
  rc=0
  LD_LIBRARY_PATH=$1 tshark -n -r capture.pcap -Y "$filter" \
    -T fields -e frame.number > "$id.$2.out" 2> "$id.$2.err" || rc=$?
  tr '\n' ' ' < "$id.$2.out" | sed 's/ $//'
  return "$rc"
}
while IFS='|' read -r id want filter; do
  sys=$(frames '' system) || { cat "$id.system.err"; exit 1; }
  # The fixture's own check: the system library selects the expected frames.
  [ "$sys" = "$want" ] || { echo "$id: system selects [$sys], expected [$want]"; exit 1; }
  rc=0
  got=$(frames "$CG_PCRE2_LIB" cg-pcre2) || rc=$?
  echo "$id: $filter: system [$sys], cg-pcre2 [$got]"
  if [ "$rc" != 0 ]; then
    failed "tshark-matches-$id" "exited $rc on cg-pcre2: $(grep -v '^Running as user' "$id.cg-pcre2.err" | head -n 3)"
  elif [ "$got" != "$sys" ]; then
    failed "tshark-matches-$id" "cg-pcre2 selects [$got], the system library [$sys]"
  else
    echo "ok tshark-matches-$id"
  fi
done <<'CASES'
literal|2|frame matches "Hello W.rld"
anchored|1|udp.payload matches "^GET /[a-z]+\\.html HTTP/1\\.[01]"
class|3|frame matches "id=[0-9]{4}"
none||frame matches "Goodbye|id=[a-z]+"
caseful|2|frame matches "(?-i)Hello"
caseful-none||frame matches "(?-i)hello world"
caseless|2|frame matches "(?i)HELLO world"
CASES
