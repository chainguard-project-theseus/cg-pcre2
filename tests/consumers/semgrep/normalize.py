# tests/consumers/semgrep/normalize.py: semgrep's --json output (stdin) as
# sorted lines, one per result and one per error, without the timings and
# other run-dependent fields (README.md). Each line starts with its rule
# id, or "-" for an error that names no rule. The last line lists the
# scanned paths.
import json
import sys

d = json.load(sys.stdin)
lines = []
for r in d.get("results", []):
    s, e = r["start"], r["end"]
    msg = r.get("extra", {}).get("message", "").replace("\n", " ")
    lines.append("%s\tresult\t%s:%d:%d-%d:%d\t%s" % (
        r["check_id"], r["path"], s["line"], s["col"], e["line"], e["col"], msg))
for err in d.get("errors", []):
    rule = err.get("rule_id") or "-"
    msg = (err.get("message") or "").replace("\n", " ")
    lines.append("%s\terror\t%s\t%s" % (rule, err.get("type"), msg))
for line in sorted(lines):
    print(line)
print("scanned\t" + " ".join(sorted(d.get("paths", {}).get("scanned", []))))
