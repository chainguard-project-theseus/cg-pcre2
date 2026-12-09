# normalize.awk: remove from pcre2test output what cg-pcre2 need not match
# (design 2 and 8, architecture.md 4.1). ci/conformance.sh applies it to the
# expected and the actual output alike before blocks.awk compares them.
#
#   - /M memory lines, frame and heap-frame sizes;
#   - the minimum limits that find_limits prints;
#   - "Subject length lower bound", an optimizer detail;
#   - JIT annotations: "JIT compilation was successful", "JIT support is not
#     available", and a trailing " (JIT)" (cg-pcre2 has no JIT, design 4.7);
#   - /B bytecode listings: the lines between a pair of 66-dash lines become
#     "bytecode not available", which is what the patched pcre2test prints.
#
# With -v diff=1 (ci/conformance-diff.sh, the differential mode, whose
# reference pcre2test runs Wolfi's libpcre2-8 with its real JIT) it also
# removes the JIT-only lines that the reference side prints and cg-pcre2's
# emulation (ABI-008) need not: "JIT compilation was not successful" (with
# its reason), which jitverify prints when the real JIT declines a pattern
# or (*NO_JIT) forbids it. A JIT stack limit error is a result, not a JIT
# annotation, so it stays and differs (ABI-008).

BEGIN { dashes = "------------------------------------------------------------------" }

$0 == dashes {
  print
  if (!inside) print "bytecode not available"
  inside = !inside
  next
}
inside { next }

/^Memory allocation - / { next }
/^Frame size for pcre2_match\(\): / { next }
/^Heapframes size in match_data: / { next }
/^Minimum (heap|match|depth) limit = / { next }
/^Subject length lower bound = / { next }
/^JIT compilation was successful$/ { next }
/^JIT support is not available in this version of PCRE2$/ { next }
diff && /^JIT compilation was not successful/ { next }

{
  sub(/ \(JIT\)$/, "")
  print
}
