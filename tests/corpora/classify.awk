# tests/corpora/classify.awk INPUT OUTPUT: match pcre2test's OUTPUT for a
# pcre2test INPUT file (README.md "Format") back to INPUT's patterns. Run by
# ci/corpora.sh. Prints, in order:
#
#   refused N      pattern N (1-based) did not compile: its echo is followed
#                  by "Failed: error <positive code> at offset ..."
#   bad L: TEXT    OUTPUT line L is a line pcre2test refused ("** ...")
#   total P S R B  INPUT has P patterns, S were echoed in OUTPUT (S < P:
#                  pcre2test stopped early), R were refused, B bad lines
#
# A pattern line is the first line after a blank one (or the start) that is
# neither blank nor a "# " comment, as pcre2test reads it. pcre2test echoes
# every input line, and the generated subject lines are indented, so an
# OUTPUT line equal to the next pattern line is that pattern's echo.

BEGIN { expect = 1 }

FNR == NR {
  if (expect) {
    if ($0 ~ /^[ \t]*$/ || $0 ~ /^#([ \t!]|$)/) next
    PAT[++np] = $0
    expect = 0
  } else if ($0 ~ /^[ \t]*$/) {
    expect = 1
  }
  next
}

{
  if (seen < np && $0 == PAT[seen + 1]) {
    seen++
    fresh = 1
    next
  }
  if (substr($0, 1, 3) == "** ") {
    nbad++
    print "bad " FNR ": " $0
  } else if (fresh && $0 ~ /^Failed: error [1-9][0-9]* at offset [0-9]+: /) {
    nref++
    print "refused " seen
  }
  fresh = 0
}

END { print "total " (np + 0) " " (seen + 0) " " (nref + 0) " " (nbad + 0) }
