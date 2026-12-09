# tests/corpora/rebar.awk: the regexes of one rebar benchmark definitions
# file (benchmarks/definitions/**.toml, rebar's FORMAT.md) as generate.awk
# records (README.md).
#
# Each [[bench]] table's `regex` is a string, an array of strings, or an
# inline table: `patterns` (a string or array), or `path` (a file under
# benchmarks/regexes) with `per-line`, `literal`, `prepend` and `append`.
# Without per-line the whole file, trimmed, is one pattern; with
# per-line = "alternate" its lines are joined with "|"; with per-line =
# "pattern" each line is a pattern, and only the first 100 lines are kept
# (the English dictionaries have 123,115). `literal` escapes each line, and
# prepend and append wrap each pattern. The regex-redux model has no regex
# of its own and is skipped.
#
# A pattern spanning several lines is joined with spaces when it starts
# with (?x) and has no "#" (white space is insignificant there), and is
# dropped otherwise.
#
# rebar's pcre2 engine (engines/pcre2) compiles `unicode = true` with
# PCRE2_UCP | PCRE2_MATCH_INVALID_UTF (which implies PCRE2_UTF) and
# `case-insensitive = true` with PCRE2_CASELESS: the modifiers
# utf,ucp,match_invalid_utf and caseless.

BEGIN { lines_per_file = 100 }

FNR == 1 {
  base = FILENAME
  sub(/\/definitions\/.*/, "", base)
  base = base "/regexes/"
}

/^\[\[/ { finish(); next }

pending != "" {
  pending = pending "\n" $0
  if (closed(pending)) { regex = pending; pending = "" }
  next
}

/^regex[ \t]*=/ {
  v = $0
  sub(/^regex[ \t]*=[ \t]*/, "", v)
  if (closed(v)) regex = v
  else pending = v
  next
}

/^unicode[ \t]*=[ \t]*true/ { unicode = 1; next }
/^case-insensitive[ \t]*=[ \t]*true/ { caseless = 1; next }
/^model[ \t]*=/ {
  v = $0
  sub(/^model[ \t]*=[ \t]*/, "", v)
  model = tstr(v, 1)
  next
}

END { finish() }

function finish(    m, n, i, c, v, key, path, perline, literal, prepend, append, P, np) {
  if (regex != "" && model != "regex-redux") {
    m = ""
    if (unicode) m = "utf,ucp,match_invalid_utf"
    if (caseless) m = m (m == "" ? "" : ",") "caseless"
    c = substr(regex, 1, 1)
    np = 0
    if (c == "[") {
      np = tarray(regex, 1, P)
    } else if (c == "{") {
      path = ""; perline = ""; literal = 0; prepend = ""; append = ""
      i = 2
      for (;;) {
        i = skipws(regex, i)
        c = substr(regex, i, 1)
        if (c == "," ) { i++; continue }
        if (c == "}" || c == "") break
        key = ""
        while (substr(regex, i, 1) ~ /^[A-Za-z0-9_-]$/) { key = key substr(regex, i, 1); i++ }
        if (key == "") break
        i = skipws(regex, i)
        if (substr(regex, i, 1) != "=") break
        i = skipws(regex, i + 1)
        c = substr(regex, i, 1)
        if (c == "[") {
          if (key == "patterns") np = tarray(regex, i, P)
          i = TNEXT
        } else if (c == "\"" || c == "'") {
          v = tstr(regex, i)
          i = TNEXT
          if (key == "path") path = v
          else if (key == "per-line") perline = v
          else if (key == "prepend") prepend = v
          else if (key == "append") append = v
          else if (key == "patterns") { P[1] = v; np = 1 }
        } else {
          v = ""
          while (substr(regex, i, 1) ~ /^[A-Za-z0-9_.+-]$/) { v = v substr(regex, i, 1); i++ }
          if (key == "literal") literal = (v == "true")
        }
      }
      if (path != "") np = from_file(base path, perline, literal, prepend, append, P)
    } else if (c == "\"" || c == "'") {
      P[1] = tstr(regex, 1)
      np = 1
    }
    for (n = 1; n <= np; n++) {
      v = oneline(P[n])
      if (v != "" || P[n] == "") print m "\t-\t" v
    }
  }
  regex = ""; pending = ""; model = ""; unicode = 0; caseless = 0
}

# Read FILE's patterns into P; returns their count.
function from_file(file, perline, literal, prepend, append, P,    l, n, L, r, all) {
  n = 0
  while ((r = (getline l < file)) > 0) {
    sub(/\r$/, "", l)
    if (perline == "") { L[++n] = l; continue }
    if (l == "") continue
    if (literal) l = quote(l)
    if (perline == "pattern") {
      if (n < lines_per_file) P[++n] = prepend l append
    } else {
      L[++n] = l
    }
  }
  close(file)
  if (r < 0) return 0
  if (perline == "pattern") return n
  all = join(L, n, perline == "" ? "\n" : "|")
  if (perline == "") {
    gsub(/^[ \t\n]+|[ \t\n]+$/, "", all)
    if (literal) all = quote(all)
  }
  P[1] = prepend all append
  return 1
}

# A[1..n] joined with sep, pairwise, so a 123,115-line file is not copied
# once per line.
function join(A, n, sep,    i, m) {
  if (n == 0) return ""
  while (n > 1) {
    m = 0
    for (i = 1; i <= n; i += 2) A[++m] = (i < n) ? A[i] sep A[i + 1] : A[i]
    n = m
  }
  return A[1]
}

function oneline(p,    q) {
  if (index(p, "\n") == 0) return p
  if (substr(p, 1, 4) != "(?x)" || index(p, "#")) return ""
  q = p
  gsub(/\n/, " ", q)
  return q
}

# Escape every ASCII punctuation character (a literal pattern).
function quote(s,    o, i, c) {
  o = ""
  for (i = 1; i <= length(s); i++) {
    c = substr(s, i, 1)
    if (c ~ /^[]\[\\.+*?(){}|^$#&~\/-]$/) o = o "\\"
    o = o c
  }
  return o
}

# Whether a TOML value is complete: no [ or { left open outside strings.
function closed(v,    i, n, c, depth) {
  depth = 0
  n = length(v)
  for (i = 1; i <= n; i++) {
    c = substr(v, i, 1)
    if (c == "\"" || c == "'") { tstr(v, i); i = TNEXT - 1; continue }
    if (c == "#") { while (i <= n && substr(v, i, 1) != "\n") i++; continue }
    if (c == "[" || c == "{") depth++
    if (c == "]" || c == "}") depth--
  }
  return depth <= 0
}

function skipws(s, i) {
  for (;;) {
    while (substr(s, i, 1) ~ /^[ \t\n]$/) i++
    if (substr(s, i, 1) != "#") return i
    while (i <= length(s) && substr(s, i, 1) != "\n") i++
  }
}

# The strings of the TOML array at s[i] == "[" into A; returns the count.
function tarray(s, i, A,    n, c) {
  n = 0
  i++
  for (;;) {
    i = skipws(s, i)
    c = substr(s, i, 1)
    if (c == ",") { i++; continue }
    if (c == "]" || c == "") { TNEXT = i + 1; return n }
    if (c != "\"" && c != "'") { TNEXT = length(s) + 1; return n }
    A[++n] = tstr(s, i)
    i = TNEXT
  }
}

# The TOML string at s[i] ('literal' or "basic"); sets TNEXT past it.
function tstr(s, i,    q, v, c, d, n, h, len) {
  q = substr(s, i, 1)
  v = ""
  n = length(s)
  i++
  while (i <= n) {
    c = substr(s, i, 1)
    if (c == q) { TNEXT = i + 1; return v }
    if (q == "\"" && c == "\\") {
      d = substr(s, i + 1, 1)
      if (d == "u" || d == "U") {
        len = d == "u" ? 4 : 8
        h = substr(s, i + 2, len)
        v = v utf8(hexval(h))
        i += 2 + len
        continue
      }
      if (d == "n") v = v "\n"
      else if (d == "t") v = v "\t"
      else if (d == "r") v = v "\r"
      else if (d == "b") v = v sprintf("%c", 8)
      else if (d == "f") v = v sprintf("%c", 12)
      else if (d == "e") v = v sprintf("%c", 27)
      else v = v d
      i += 2
      continue
    }
    v = v c
    i++
  }
  TNEXT = n + 1
  return v
}

function utf8(cp) {
  if (cp < 0) return ""
  if (cp < 128) return sprintf("%c", cp)
  if (cp < 2048) return sprintf("%c%c", 192 + int(cp / 64), 128 + cp % 64)
  if (cp < 65536)
    return sprintf("%c%c%c", 224 + int(cp / 4096), 128 + int(cp / 64) % 64, 128 + cp % 64)
  return sprintf("%c%c%c%c", 240 + int(cp / 262144), 128 + int(cp / 4096) % 64,
    128 + int(cp / 64) % 64, 128 + cp % 64)
}

function hexval(s,    i, v, d) {
  if (s == "" || length(s) > 8) return -1
  v = 0
  for (i = 1; i <= length(s); i++) {
    d = index("0123456789abcdef", tolower(substr(s, i, 1)))
    if (d == 0) return -1
    v = v * 16 + d - 1
  }
  return v
}
