# blocks.awk: compare pcre2test output with the expected output one pattern
# block at a time (ci/conformance.sh, tests/upstream/README.md).
#
#   awk -v prefix=testinput2 -f blocks.awk TESTINPUT EXPECTED ACTUAL
#
# prints "PASS <prefix>:<line>" or "FAIL <prefix>:<line>" for each block, where
# <line> is the line of the pattern in TESTINPUT. With -v show=<key> it prints
# that block's expected and actual lines instead. EXPECTED and ACTUAL are
# already normalized (normalize.awk).
#
# ci/conformance-diff.sh (the differential mode) adds two variables:
# -v suffix=:jit appends a suffix to every key, and -v report=1 prints each
# differing block in diff form instead ("=== <key>", "--- <wlabel>",
# "+++ <alabel>", the common leading and trailing lines with a space, the
# rest with - and +).
#
# Blocks. pcre2test echoes every input line it reads, so the output contains
# each pattern line verbatim. A block starts at a pattern line (or a #pop or
# #popcopy command) and runs to the next one; comments and commands before the
# first pattern belong to the first block. The boundaries are found in order,
# each searched for after the previous one. A boundary that the expected
# output does not contain (a line inside a false #if) is dropped; one that
# the actual output lacks leaves its block empty there, so it fails.

function is_delim(c) {
  return index("/!\"'`%&-=_:;,@~", c) > 0
}

# The modifiers of a one-line pattern: the text after the closing delimiter.
function pushes(line,    d, i, last, mods) {
  d = substr(line, 1, 1)
  last = 0
  for (i = 2; i <= length(line); i++)
    if (substr(line, i, 1) == d && substr(line, i - 1, 1) != "\\") last = i
  if (last == 0) return 0
  mods = substr(line, last + 1)
  return mods ~ /(^|,)[ \t]*push(copy|tablescopy)?[ \t]*(,|$)/
}

FNR == 1 { file++ }

# Pass 1: the boundaries in the test input.
file == 1 {
  line = $0
  if (state == "data") {
    if (line ~ /^[ \t]*$/) state = "re"
    next
  }
  if (line ~ /^[ \t]*$/) next
  if (line ~ /^#pop(copy)?([ \t]|$)/) {
    nb++; bline[nb] = FNR; btext[nb] = line
    state = "data"
    next
  }
  if (substr(line, 1, 1) == "#") next
  nb++; bline[nb] = FNR; btext[nb] = line
  state = (is_delim(substr(line, 1, 1)) && pushes(line))? "re" : "data"
  next
}

file == 2 { ne++; want[ne] = $0; next }
file == 3 { na++; got[na] = $0; next }

# Find the boundaries in one output; start[k] is 0 when k is absent.
function locate(lines, n, start,    k, j, pos) {
  pos = 1
  for (k = 1; k <= nb; k++) {
    start[k] = 0
    if (k in dropped) continue
    for (j = pos; j <= n; j++)
      if (lines[j] == btext[k]) break
    if (j <= n) { start[k] = j; pos = j + 1 }
  }
}

# The text of block k (from start[k] to the next present boundary).
function block(lines, n, start, k, first,    j, e, s, i, out) {
  if (start[k] == 0) return "\001absent"
  s = (k == first)? 1 : start[k]
  e = n
  for (j = k + 1; j <= nb; j++)
    if (start[j] > 0) { e = start[j] - 1; break }
  out = ""
  for (i = s; i <= e; i++) out = out lines[i] "\n"
  return out
}

# The lines of block text t (each ends in a newline) into arr; returns n.
function lines(t, arr,    n) {
  n = split(t, arr, "\n")
  return (n > 0 && arr[n] == "")? n - 1 : n
}

function print_diff(key, e, a,    E, A, ne, na, p, s, i) {
  print "=== " key
  print "--- " ((wlabel != "")? wlabel : "expected")
  print "+++ " ((alabel != "")? alabel : "actual")
  if (a == "\001absent") {
    ne = lines(e, E)
    for (i = 1; i <= ne; i++) print "-" E[i]
    print "+(the block is missing: pcre2test stopped or skipped it)"
    return
  }
  ne = lines(e, E); na = lines(a, A)
  for (p = 0; p < ne && p < na && E[p + 1] == A[p + 1]; p++) ;
  for (s = 0; s < ne - p && s < na - p && E[ne - s] == A[na - s]; s++) ;
  for (i = 1; i <= p; i++) print " " E[i]
  for (i = p + 1; i <= ne - s; i++) print "-" E[i]
  for (i = p + 1; i <= na - s; i++) print "+" A[i]
  for (i = ne - s + 1; i <= ne; i++) print " " E[i]
}

END {
  locate(want, ne, es)
  first = 0
  for (k = 1; k <= nb; k++) {
    if (es[k] == 0) dropped[k] = 1
    else if (first == 0) first = k
  }
  locate(got, na, gs)
  for (k = 1; k <= nb; k++) {
    if (k in dropped) continue
    key = prefix ":" bline[k] suffix
    e = block(want, ne, es, k, first)
    a = block(got, na, gs, k, first)
    if (report != "") {
      if (e != a) print_diff(key, e, a)
      continue
    }
    if (show != "") {
      if (key != show) continue
      printf "--- expected (%s)\n%s", key, e
      if (a == "\001absent") print "+++ actual: block missing (pcre2test stopped or skipped it)"
      else printf "+++ actual\n%s", a
      continue
    }
    print ((e == a)? "PASS " : "FAIL ") key
  }
}
