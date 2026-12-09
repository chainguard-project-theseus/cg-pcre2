"""tests/consumers/gdal/regexp-diff.py: GDAL's SQLite REGEXP, differential.

Usage: python3 regexp-diff.py CASES

Runs every case of CASES (regexp-cases.txt: `SUBJECT<TAB>PATTERN` lines,
`#` comments and blank lines skipped) through GDAL's REGEXP function
(ogr/ogrsf_frmts/sqlite/ogrsqliteregexp.cpp, pcre2_compile, then
pcre2_jit_compile when PCRE2_CONFIG_JIT says so, then pcre2_match) in two
places: a database of GDAL's SQLite driver, and the SQLITE dialect over a
datasource of the Memory driver. Prints one line per case and place,

    <sqlite|dialect>:<line of CASES> <TAB> <1|0|NULL|error: GDAL's message>

and last the path of the libpcre2-8 this process mapped, so run.sh can
check which library a run used. run.sh runs it on the system libpcre2-8
and on cg-pcre2's and reports every line that differs.
"""

import sys

from osgeo import gdal, ogr

gdal.UseExceptions()


def quote(s):
    return "'" + s.replace("'", "''") + "'"


def run(ds, dialect, subject, pattern):
    sql = "SELECT %s REGEXP %s" % (quote(subject), quote(pattern))
    gdal.ErrorReset()
    try:
        with gdal.quiet_errors():
            lyr = ds.ExecuteSQL(sql, dialect=dialect)
    except RuntimeError as e:
        return "error: " + str(e).replace("\n", " ")
    if lyr is None:
        return "error: " + gdal.GetLastErrorMsg().replace("\n", " ")
    try:
        f = lyr.GetNextFeature()
        if f is None:
            return "error: no row"
        v = f.GetField(0)
        return "NULL" if v is None else str(v)
    finally:
        ds.ReleaseResultSet(lyr)


def main():
    cases = []
    with open(sys.argv[1], encoding="utf-8") as fh:
        for n, line in enumerate(fh, 1):
            line = line.rstrip("\n")
            if not line.strip() or line.startswith("#"):
                continue
            subject, sep, pattern = line.partition("\t")
            if not sep:
                sys.exit("%s:%d: no TAB between subject and pattern" % (sys.argv[1], n))
            cases.append((n, subject, pattern))

    places = [
        ("sqlite", ogr.GetDriverByName("SQLite").CreateDataSource("/vsimem/regexp.db"), None),
        ("dialect", ogr.GetDriverByName("Memory").CreateDataSource("regexp"), "SQLITE"),
    ]
    for name, ds, dialect in places:
        for n, subject, pattern in cases:
            print("%s:%d\t%s" % (name, n, run(ds, dialect, subject, pattern)), flush=True)

    with open("/proc/self/maps") as maps:
        libs = sorted({l.split()[-1] for l in maps if "libpcre2-8.so" in l})
    print("# libpcre2-8: " + " ".join(libs))


main()
