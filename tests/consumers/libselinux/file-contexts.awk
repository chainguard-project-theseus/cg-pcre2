# tests/consumers/libselinux/file-contexts.awk: a file_contexts from the
# reference policy's .fc module files (README.md). The .fc files are m4
# input; this keeps the lines that need no m4 beyond gen_context():
#
#   - lines inside ifdef/ifndef/ifelse blocks (distro and build options)
#     are dropped, as are lines with other macros (HOME_DIR, HOME_ROOT,
#     USER, ROLE, `...') and lines without a context;
#   - gen_context(CONTEXT,LEVEL[,...]) becomes CONTEXT:LEVEL, with
#     mls_systemhigh and mcs_systemhigh spelled out;
#   - the first spec for a (path, file type) pair wins, so libselinux sees
#     no duplicates.
#
# Output: "PATH [TYPE] CONTEXT" lines, in input order.
FNR == 1 { depth = 0 }
{
  line = $0
  sub(/#.*/, "", line)
  if (line ~ /^[ \t]*$/) next
  # Block macros: count the opening ones and the `')' that close them.
  if (line ~ /^[ \t]*(ifdef|ifndef|ifelse)\(/) {
    if (line !~ /'\)[ \t]*$/) depth++
    next
  }
  if (line ~ /^[ \t]*'\)[ \t]*$/) { if (depth > 0) depth--; next }
  if (depth > 0) next
  if (line ~ /[`']|HOME_DIR|HOME_ROOT|USER|ROLE|%\{/) next
  n = split(line, f, /[ \t]+/)
  # split keeps an empty first field for leading blanks.
  k = 0
  for (i = 1; i <= n; i++) if (f[i] != "") w[++k] = f[i]
  # The context is the rest of the line from the first word that starts
  # with gen_context( or is <<none>>.
  path = w[1]
  type = ""
  ctx = ""
  for (i = 2; i <= k; i++) {
    if (w[i] ~ /^-[-bcdlps]$/ && ctx == "" && type == "") { type = w[i]; continue }
    ctx = ctx w[i]
  }
  if (ctx == "<<none>>") {
    # keep
  } else if (ctx ~ /^gen_context\(/) {
    sub(/^gen_context\(/, "", ctx)
    sub(/\)$/, "", ctx)
    split(ctx, c, ",")
    level = c[2]
    gsub(/mls_systemhigh|mcs_systemhigh/, "s15:c0.c1023", level)
    ctx = c[1] ":" level
  } else {
    next
  }
  key = path " " type
  if (key in seen) next
  seen[key] = 1
  if (type != "") print path "\t" type "\t" ctx
  else print path "\t\t" ctx
}
