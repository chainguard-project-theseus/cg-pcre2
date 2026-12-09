"""tests/consumers/modsecurity/crs.py: the OWASP CRS regression tests
through libmodsecurity's C API (README.md).

    python3 crs.py run LIBMODSECURITY CONF TESTDIR OUT
    python3 crs.py compare BASELINE OUT PREFIX

Loads CONF (ModSecurity's recommended configuration, then the CRS) into
LIBMODSECURITY once, then sends every stage of every CRS test YAML under
TESTDIR through a transaction: connection, URI, request headers, request
body, logging. Writes one line per stage to OUT,

    crs/RULE-TEST[-STAGE] ID,ID,...

the sorted rule ids ModSecurity logged for it ("-" for none). It also
prints how many stages meet their test's log expectations (expect_ids /
no_expect_ids), a check that the requests are realistic enough to trigger
the rules they test.

`compare` reads two such files (the system libpcre2-8's, then cg-pcre2's) and
prints PREFIX + RULE for each CRS rule whose detections differ in any
stage, the unit a wrong answer shows up in (one rule's regex), with both
answers as RULE:SYSTEM>CG-PCRE2:CRC: the number of stages in which only
the system library's run logged the rule, then only cg-pcre2's, and the
CRC-32 of those stages' sorted "STAGE lost|gained" lines, so a stage
that moves changes the id (#1452). The stages behind each rule go to
stderr.
"""

import base64
import ctypes
import os
import re
import sys
import time
import zlib

import yaml

LOGCB = ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_void_p)
ID = re.compile(rb'\[id "(\d+)"\]')


def load(lib_path):
    lib = ctypes.CDLL(lib_path)
    vp, cp, i, sz = ctypes.c_void_p, ctypes.c_char_p, ctypes.c_int, ctypes.c_size_t
    sigs = {
        "msc_init": (vp, []),
        "msc_set_connector_info": (None, [vp, cp]),
        "msc_set_log_cb": (None, [vp, LOGCB]),
        "msc_create_rules_set": (vp, []),
        "msc_rules_add_file": (i, [vp, cp, ctypes.POINTER(cp)]),
        "msc_new_transaction": (vp, [vp, vp, vp]),
        "msc_process_connection": (i, [vp, cp, i, cp, i]),
        "msc_process_uri": (i, [vp, cp, cp, cp]),
        "msc_add_n_request_header": (i, [vp, cp, sz, cp, sz]),
        "msc_process_request_headers": (i, [vp]),
        "msc_append_request_body": (i, [vp, cp, sz]),
        "msc_process_request_body": (i, [vp]),
        "msc_process_logging": (i, [vp]),
        "msc_transaction_cleanup": (None, [vp]),
    }
    for name, (res, args) in sigs.items():
        f = getattr(lib, name)
        f.restype = res
        f.argtypes = args
    return lib


def raw(v):
    if v is None:
        return b""
    if isinstance(v, bytes):
        return v
    return str(v).encode("utf-8", "surrogateescape")


def request(inp):
    """(method, uri, version, [(name, value)], body) for one stage input."""
    if inp.get("encoded_request"):
        data = base64.b64decode(inp["encoded_request"])
        head, _, body = data.partition(b"\r\n\r\n")
        lines = head.split(b"\r\n")
        parts = lines[0].split(b" ")
        method, uri = parts[0], parts[1] if len(parts) > 1 else b"/"
        version = parts[2] if len(parts) > 2 else b"HTTP/1.1"
        headers = []
        for line in lines[1:]:
            k, _, v = line.partition(b":")
            headers.append((k.strip(), v.strip()))
        return method, uri, version, headers, body
    method = raw(inp.get("method", "GET"))
    uri = raw(inp.get("uri", "/"))
    version = raw(inp.get("version", "HTTP/1.1"))
    hdrs = inp.get("headers") or {}
    if isinstance(hdrs, dict):
        headers = [(raw(k), raw(v)) for k, v in hdrs.items()]
    else:
        headers = [(raw(h.get("name")), raw(h.get("value"))) for h in hdrs]
    data = inp.get("data")
    if isinstance(data, list):
        data = "\r\n".join(str(d) for d in data)
    body = raw(data)
    # go-ftw's default (autocomplete_headers): a body gets a
    # Content-Length and, without one, a form Content-Type.
    if inp.get("autocomplete_headers", True) and body:
        names = {k.lower() for k, _ in headers}
        if b"content-length" not in names:
            headers.append((b"Content-Length", str(len(body)).encode()))
        if b"content-type" not in names:
            headers.append((b"Content-Type", b"application/x-www-form-urlencoded"))
    return method, uri, version, headers, body


def compare(base, out, prefix):
    def read(path):
        with open(path) as f:
            return dict((l.split()[0], set(l.split()[1].split(",")) - {"-"})
                        for l in f if l.strip())
    a, b = read(base), read(out)
    if set(a) != set(b):
        sys.exit("crs.py: %s and %s have different stages" % (base, out))
    rules = {}
    for stage in sorted(a):
        for r in a[stage] ^ b[stage]:
            how = "lost" if r in a[stage] else "gained"
            rules.setdefault(int(r), []).append("%s %s" % (stage, how))
    for r in sorted(rules):
        lost = sum(1 for s in rules[r] if s.endswith(" lost"))
        # The CRC of the sorted "STAGE lost|gained" lines pins which
        # stages differ, not only how many.
        crc = zlib.crc32("\n".join(sorted(rules[r])).encode())
        print("%s%d:%d>%d:%08x" % (prefix, r, lost, len(rules[r]) - lost, crc))
        sys.stderr.write("%s%d: %d stages: %s\n" % (
            prefix, r, len(rules[r]), ", ".join(rules[r][:8]) +
            (", ..." if len(rules[r]) > 8 else "")))


def run(lib_path, conf, testdir, out):
    lib = load(lib_path)
    msc = lib.msc_init()
    lib.msc_set_connector_info(msc, b"cg-pcre2 CRS driver")
    logged = []

    def on_log(_data, msg):
        if msg:
            logged.extend(ID.findall(ctypes.string_at(msg)))

    cb = LOGCB(on_log)
    lib.msc_set_log_cb(msc, cb)
    rules = lib.msc_create_rules_set()
    err = ctypes.c_char_p()
    n = lib.msc_rules_add_file(rules, conf.encode(), ctypes.byref(err))
    if n < 0:
        sys.exit("crs.py: loading %s failed: %s" % (conf, err.value))
    print("crs.py: %d rules loaded" % n)

    files = []
    for d, _, names in os.walk(testdir):
        files += [os.path.join(d, f) for f in names if f.endswith(".yaml")]
    stages = met = checked = 0
    start = time.time()
    with open(out, "w") as o:
        for path in sorted(files):
            with open(path, "rb") as f:
                doc = yaml.safe_load(f)
            if not isinstance(doc, dict) or "tests" not in doc:
                continue
            rule = doc.get("rule_id", os.path.basename(path)[:-5])
            for test in doc["tests"]:
                tid = "crs/%s-%s" % (rule, test.get("test_id", "?"))
                st = test.get("stages") or []
                for k, stage in enumerate(st, 1):
                    stage = stage.get("stage", stage)
                    inp = stage.get("input") or {}
                    method, uri, version, headers, body = request(inp)
                    if version.upper().startswith(b"HTTP/"):
                        version = version[5:]
                    del logged[:]
                    t = lib.msc_new_transaction(msc, rules, None)
                    lib.msc_process_connection(t, b"192.0.2.1", 40000, b"127.0.0.1",
                                               int(inp.get("port", 80)))
                    lib.msc_process_uri(t, uri, method, version)
                    for k2, v2 in headers:
                        lib.msc_add_n_request_header(t, k2, len(k2), v2, len(v2))
                    lib.msc_process_request_headers(t)
                    if body:
                        lib.msc_append_request_body(t, body, len(body))
                    lib.msc_process_request_body(t)
                    lib.msc_process_logging(t)
                    lib.msc_transaction_cleanup(t)
                    ids = sorted({int(x) for x in logged})
                    name = tid if len(st) == 1 else "%s-%d" % (tid, k)
                    o.write("%s %s\n" % (name, ",".join(map(str, ids)) or "-"))
                    stages += 1
                    log = (stage.get("output") or {}).get("log") or {}
                    want = log.get("expect_ids") or []
                    if "expect_id" in log:
                        want = [log["expect_id"]]
                    nowant = log.get("no_expect_ids") or []
                    if "no_expect_id" in log:
                        nowant = [log["no_expect_id"]]
                    if want or nowant:
                        checked += 1
                        s = set(ids)
                        if all(int(x) in s for x in want) and not any(int(x) in s for x in nowant):
                            met += 1
    print("crs.py: %d stages from %d files in %.0fs; %d of the %d with log "
          "expectations meet them" % (stages, len(files), time.time() - start, met, checked))


if __name__ == "__main__":
    if len(sys.argv) == 6 and sys.argv[1] == "run":
        run(*sys.argv[2:6])
    elif len(sys.argv) == 5 and sys.argv[1] == "compare":
        compare(*sys.argv[2:5])
    else:
        sys.exit(__doc__)
