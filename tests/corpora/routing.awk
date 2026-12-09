# tests/corpora/routing.awk: route regexes in one Symfony or Laravel PHP
# file as generate.awk records (README.md).
#
# The file is scanned as PHP: comments are skipped, and each string
# expression (a '...' or "..." literal, or several joined with ".") is
# decoded the way PHP decodes it. A string with variable interpolation is
# skipped. An expression is a route regex when:
#
#   - it is a compiled Symfony regex, {^...}FLAGS: the expected
#     RouteCompiler output in Symfony's tests and the regexes of its
#     compiled matcher fixtures (several routes in one regex, with (*:N)
#     marks);
#   - it is a requirement: a Symfony Requirement constant (const NAME =
#     '...' in Requirement.php), or a Laravel ->where('name', '...') or
#     assignExpressionToParameters($parameters, '...'). It is wrapped the
#     way RouteCompiler wraps a path variable, {^/x/(?P<p>REQ)$}sD, after
#     dropping a leading ^ and trailing $ (Route::sanitizeRequirement).
#     Laravel routes set the utf8 option, which adds the u flag.
#
# PHP's preg flags become pcre2test modifiers (ext/pcre/php_pcre.c): i
# caseless, m multiline, s dotall, x extended, u utf,ucp, D
# dollar_endonly, U ungreedy, A anchored, J dupnames, n no_auto_capture.
# X and S do nothing in PCRE2 and are dropped.

{ src = src $0 "\n" }

END {
  n = length(src)
  i = 1
  ctx = ""
  while (i <= n) {
    c = substr(src, i, 1)
    d = substr(src, i + 1, 1)
    if ((c == "/" && d == "/") || (c == "#" && d != "[")) {
      e = index(substr(src, i), "\n")
      i = e ? i + e : n + 1
      ctx = ctx " "
    } else if (c == "/" && d == "*") {
      e = index(substr(src, i + 2), "*/")
      i = e ? i + e + 3 : n + 1
      ctx = ctx " "
    } else if (c == "'" || c == "\"") {
      val = ""
      ok = 1
      for (;;) {
        val = val str(i)
        if (!STROK) ok = 0
        i = STRNEXT
        # A "." joining another literal continues the expression.
        j = i
        while (substr(src, j, 1) ~ /^[ \t\n]$/) j++
        if (substr(src, j, 1) != ".") break
        j++
        while (substr(src, j, 1) ~ /^[ \t\n]$/) j++
        q = substr(src, j, 1)
        if (q != "'" && q != "\"") break
        i = j
      }
      if (ok) route(ctx, val)
      ctx = ctx "S"
    } else {
      ctx = ctx c
      i++
    }
    if (length(ctx) > 200) ctx = substr(ctx, length(ctx) - 99)
  }
}

function route(ctx, v,    k, j) {
  if (v ~ /^\{\^.*\}[A-Za-z]*$/) {
    k = 0
    for (j = length(v); j > 1; j--)
      if (substr(v, j, 1) == "}") { k = j; break }
    print mods(substr(v, k + 1)) "\t-\t" substr(v, 2, k - 2)
  } else if (FILENAME ~ /Requirement\.php$/ && ctx ~ /const[ \t]+[A-Z0-9_]+[ \t]*=[ \t]*$/) {
    print mods("sD") "\t-\t" wrap(v)
  } else if (ctx ~ /assignExpressionToParameters\(\$[A-Za-z_]+,[ \t]*$/ ||
             ctx ~ /->where\([ \t]*S[ \t]*,[ \t]*$/) {
    print mods("sDu") "\t-\t" wrap(v)
  }
}

function wrap(r) {
  if (substr(r, 1, 1) == "^") r = substr(r, 2)
  else if (substr(r, 1, 2) == "\\A") r = substr(r, 3)
  if (substr(r, length(r)) == "$") r = substr(r, 1, length(r) - 1)
  else if (substr(r, length(r) - 1) == "\\z") r = substr(r, 1, length(r) - 2)
  return "^/x/(?P<p>" r ")$"
}

function mods(f,    m) {
  m = ""
  if (index(f, "i")) m = m ",caseless"
  if (index(f, "m")) m = m ",multiline"
  if (index(f, "s")) m = m ",dotall"
  if (index(f, "x")) m = m ",extended"
  if (index(f, "u")) m = m ",utf,ucp"
  if (index(f, "D")) m = m ",dollar_endonly"
  if (index(f, "U")) m = m ",ungreedy"
  if (index(f, "A")) m = m ",anchored"
  if (index(f, "J")) m = m ",dupnames"
  if (index(f, "n")) m = m ",no_auto_capture"
  return substr(m, 2)
}

# The PHP string literal starting at src[i]: returns its value, sets
# STRNEXT past it and STROK to 0 if it interpolates a variable or is
# unterminated.
function str(i,    q, v, c, d, e, h, n) {
  q = substr(src, i, 1)
  v = ""
  STROK = 1
  n = length(src)
  i++
  while (i <= n) {
    c = substr(src, i, 1)
    if (c == q) {
      STRNEXT = i + 1
      return v
    }
    if (c == "\\") {
      d = substr(src, i + 1, 1)
      if (q == "'") {
        if (d == "'" || d == "\\") { v = v d; i += 2 } else { v = v c; i++ }
        continue
      }
      if (d == "\\" || d == "\"" || d == "$") { v = v d; i += 2; continue }
      # PCRE2 reads these escapes as PHP would decode them; \v is a class
      # in PCRE2, so it becomes \x0b.
      if (d == "n" || d == "t" || d == "r" || d == "f" || d == "e") { v = v c d; i += 2; continue }
      if (d == "v") { v = v "\\x0b"; i += 2; continue }
      if (d == "x" && substr(src, i + 2, 1) ~ /^[0-9A-Fa-f]$/) {
        h = substr(src, i + 2, 1)
        if (substr(src, i + 3, 1) ~ /^[0-9A-Fa-f]$/) h = h substr(src, i + 3, 1)
        v = v byte(hexval(h))
        i += 2 + length(h)
        continue
      }
      if (d ~ /^[0-7]$/) {
        h = d
        if (substr(src, i + 2, 1) ~ /^[0-7]$/) {
          h = h substr(src, i + 2, 1)
          if (substr(src, i + 3, 1) ~ /^[0-7]$/) h = h substr(src, i + 3, 1)
        }
        v = v byte(octval(h) % 256)
        i += 1 + length(h)
        continue
      }
      if (d == "u" && substr(src, i + 2, 1) == "{") {
        e = index(substr(src, i + 3), "}")
        if (e) {
          v = v utf8(hexval(substr(src, i + 3, e - 1)))
          i += e + 3
          continue
        }
      }
      v = v c
      i++
      continue
    }
    if (q == "\"" && c == "$" && substr(src, i + 1, 1) ~ /^[A-Za-z_{]$/) STROK = 0
    if (q == "\"" && c == "{" && substr(src, i + 1, 1) == "$") STROK = 0
    v = v c
    i++
  }
  STROK = 0
  STRNEXT = n + 1
  return v
}

# A decoded byte: a control character stays an escape PCRE2 reads.
function byte(b) {
  if (b < 32 || b == 127) return sprintf("\\x%02x", b)
  return sprintf("%c", b)
}

function utf8(cp) {
  if (cp < 0) return ""
  if (cp < 128) return byte(cp)
  if (cp < 2048) return sprintf("%c%c", 192 + int(cp / 64), 128 + cp % 64)
  if (cp < 65536)
    return sprintf("%c%c%c", 224 + int(cp / 4096), 128 + int(cp / 64) % 64, 128 + cp % 64)
  return sprintf("%c%c%c%c", 240 + int(cp / 262144), 128 + int(cp / 4096) % 64,
    128 + int(cp / 64) % 64, 128 + cp % 64)
}

function hexval(s,    i, v, d) {
  if (s == "" || length(s) > 6) return -1
  v = 0
  for (i = 1; i <= length(s); i++) {
    d = index("0123456789abcdef", tolower(substr(s, i, 1)))
    if (d == 0) return -1
    v = v * 16 + d - 1
  }
  return v
}

function octval(s,    i, v) {
  v = 0
  for (i = 1; i <= length(s); i++) v = v * 8 + substr(s, i, 1)
  return v
}
