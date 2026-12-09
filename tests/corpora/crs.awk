# tests/corpora/crs.awk: SecRule @rx operators of one ModSecurity
# configuration file as generate.awk records (README.md).
#
# Lines ending in a backslash continue on the next line. A SecRule's second
# argument is its operator: "@rx PATTERN", "!@rx PATTERN", or a bare
# PATTERN (ModSecurity's implicit @rx). Other operators, and patterns with
# a %{...} macro (expanded at run time), are skipped. In a quoted argument
# \" is a quote.
#
# libmodsecurity v3 compiles @rx with PCRE2_DOTALL | PCRE2_MULTILINE
# (src/utils/regex.cc, src/operators/rx.cc), so every record has the
# modifiers dotall,multiline. CRS writes its flags inline ((?i), (?s)),
# which stay in the pattern. Hints: http (CRS matches requests) and lower
# when the rule's transformations end with t:lowercase in effect (t:none
# resets them), as ModSecurity lowercases the input before matching.

{
  sub(/\r$/, "")
  if (substr($0, length($0)) == "\\") {
    buf = buf substr($0, 1, length($0) - 1)
    next
  }
  directive(buf $0)
  buf = ""
}

END { if (buf != "") directive(buf) }

function directive(l,    n, op, pat, lower, na, i, a, A) {
  sub(/^[ \t]+/, "", l)
  if (l !~ /^SecRule[ \t]/) return
  n = tokens(substr(l, 8))
  if (n < 2) return
  op = T[2]
  if (substr(op, 1, 1) == "!") op = substr(op, 2)
  if (op ~ /^@rx([ \t]|$)/) {
    pat = substr(op, 4)
    sub(/^[ \t]+/, "", pat)
  } else if (substr(op, 1, 1) == "@") {
    return
  } else {
    pat = op
  }
  if (index(pat, "%{")) return
  lower = 0
  if (n >= 3) {
    na = split(T[3], A, ",")
    for (i = 1; i <= na; i++) {
      a = A[i]
      gsub(/^[ \t]+|[ \t]+$/, "", a)
      if (a == "t:none") lower = 0
      else if (a == "t:lowercase") lower = 1
    }
  }
  print "dotall,multiline\t" (lower ? "http,lower" : "http") "\t" pat
}

# Split s into T[1..n]: words, or "..." / '...' strings without the quotes.
function tokens(s,    n, i, len, c, q, v) {
  split("", T)
  n = 0
  i = 1
  len = length(s)
  while (i <= len) {
    c = substr(s, i, 1)
    if (c == " " || c == "\t") { i++; continue }
    v = ""
    if (c == "\"" || c == "'") {
      q = c
      i++
      while (i <= len) {
        c = substr(s, i, 1)
        if (c == "\\" && substr(s, i + 1, 1) == q) {
          v = v q
          i += 2
          continue
        }
        if (c == q) break
        v = v c
        i++
      }
      i++
    } else {
      while (i <= len) {
        c = substr(s, i, 1)
        if (c == " " || c == "\t") break
        v = v c
        i++
      }
    }
    T[++n] = v
  }
  return n
}
