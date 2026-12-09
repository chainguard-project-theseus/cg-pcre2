# tests/corpora/nginx.awk: nginx location regexes in one file as
# generate.awk records (README.md).
#
# A regex location is `location ~ REGEX` or `location ~* REGEX` anywhere on
# a line (nginx-tests embed nginx.conf in Perl). ingress-nginx's Go tests
# also write the location argument alone, as a Go raw string starting
# `~* "`: those count too. REGEX is a "..." or '...' string, or a bare word
# ending at white space, "{" or ";". nginx's configuration parser turns \",
# \' and \\ into the character and keeps any other backslash pair, which
# PCRE2 then reads (\t, \n and \r mean the same to both). A REGEX holding a
# Go template action ({{) is skipped.
#
# nginx compiles a location regex with no options for ~ and with
# PCRE2_CASELESS for ~* (src/core/ngx_regex.c), so ~* gets the caseless
# modifier.

{
  s = $0
  while (match(s, /(location[ \t]+|`)~\*?[ \t]+/)) {
    m = substr(s, RSTART, RLENGTH)
    s = substr(s, RSTART + RLENGTH)
    if (substr(m, 1, 1) == "`" && substr(s, 1, 1) != "\"") continue
    re = arg(s)
    if (ARGLEN == 0) continue
    s = substr(s, ARGLEN + 1)
    if (index(re, "{{")) continue
    print (index(m, "~*") ? "caseless" : "") "\t-\t" re
  }
}

# The configuration argument at the start of s, unescaped; ARGLEN is the
# number of bytes it took (0 if there is none or a string is unterminated).
function arg(s,    n, i, c, q, raw) {
  n = length(s)
  ARGLEN = 0
  c = substr(s, 1, 1)
  raw = ""
  if (c == "\"" || c == "'") {
    q = c
    for (i = 2; i <= n; i++) {
      c = substr(s, i, 1)
      if (c == "\\" && i < n) {
        raw = raw c substr(s, i + 1, 1)
        i++
        continue
      }
      if (c == q) break
      raw = raw c
    }
    if (i > n) return ""
    ARGLEN = i
  } else {
    for (i = 1; i <= n; i++) {
      c = substr(s, i, 1)
      if (c == " " || c == "\t" || c == "{" || c == ";") break
      if (c == "\\" && i < n) {
        raw = raw c substr(s, i + 1, 1)
        i++
        continue
      }
      raw = raw c
    }
    ARGLEN = i - 1
    if (raw == "") return ""
  }
  return unescape(raw)
}

function unescape(s,    o, i, n, c, d) {
  o = ""
  n = length(s)
  for (i = 1; i <= n; i++) {
    c = substr(s, i, 1)
    d = substr(s, i + 1, 1)
    if (c == "\\" && (d == "\"" || d == "'" || d == "\\")) {
      o = o d
      i++
    } else if (c == "\\" && d != "") {
      o = o c d
      i++
    } else {
      o = o c
    }
  }
  return o
}
