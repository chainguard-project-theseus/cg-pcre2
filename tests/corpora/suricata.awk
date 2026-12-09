# tests/corpora/suricata.awk: the pcre: keywords of one Suricata rules file
# as generate.awk records (README.md). Every line is scanned, so rules
# disabled with a leading "#" count too.
#
# A keyword is pcre:"/REGEX/FLAGS" (optionally pcre:!"..."), where the
# quoted value ends at the first unescaped quote, REGEX runs to the last
# "/", and FLAGS ends at a comma (a capture variable list follows). REGEX is
# kept as written: Suricata hands it, escapes included, to pcre2_compile.
# FLAGS' PCRE letters become pcre2test modifiers (src/detect-pcre.c):
# i caseless, s dotall, m multiline, x extended, A anchored, E
# dollar_endonly, G ungreedy. Suricata's own letters (R, U, P, H, ...) pick
# buffers and are dropped. Suricata also sets PCRE2_NO_AUTO_CAPTURE when no
# capture variable is named; that is not mapped.

{
  s = $0
  while ((i = index(s, "pcre:")) > 0) {
    s = substr(s, i + 5)
    v = s
    sub(/^[ \t]*!?[ \t]*/, "", v)
    if (substr(v, 1, 1) != "\"") continue
    val = ""
    j = 2
    n = length(v)
    while (j <= n) {
      c = substr(v, j, 1)
      if (c == "\\" && j < n) {
        val = val c substr(v, j + 1, 1)
        j += 2
        continue
      }
      if (c == "\"") break
      val = val c
      j++
    }
    if (j > n || substr(val, 1, 1) != "/") continue
    k = 0
    for (j = length(val); j > 1; j--)
      if (substr(val, j, 1) == "/") { k = j; break }
    if (k == 0) continue
    re = substr(val, 2, k - 2)
    flags = substr(val, k + 1)
    sub(/,.*/, "", flags)
    mods = ""
    if (index(flags, "i")) mods = mods ",caseless"
    if (index(flags, "s")) mods = mods ",dotall"
    if (index(flags, "m")) mods = mods ",multiline"
    if (index(flags, "x")) mods = mods ",extended"
    if (index(flags, "A")) mods = mods ",anchored"
    if (index(flags, "E")) mods = mods ",dollar_endonly"
    if (index(flags, "G")) mods = mods ",ungreedy"
    print substr(mods, 2) "\t-\t" re
  }
}
