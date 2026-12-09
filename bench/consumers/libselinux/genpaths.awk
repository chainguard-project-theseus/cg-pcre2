# bench/consumers/libselinux/genpaths.awk: a file tree for setfiles to
# label, from a file_contexts (awk -v n=N -f genpaths.awk file_contexts).
# Each of n paths is a spec's literal prefix (the path up to its first
# regex character) with zero to two generated components after it, so the
# paths reach the specs' regexes. grep/genlog.awk's fixed-seed LCG picks
# them, so the tree is the same on every machine. Output: "d PATH" for
# each directory, then "f PATH" for each file, sorted.
function rnd(k) { seed = (seed * 16807) % 2147483647; return seed % k }
# stem(re): the literal prefix of a spec's path regex.
function stem(re,   out, i, c) {
  out = ""
  for (i = 1; i <= length(re); i++) {
    c = substr(re, i, 1)
    if (c == "\\") {
      c = substr(re, i + 1, 1)
      if (c !~ /[.+\-_@~]/) break
      out = out c
      i++
    } else if (index(".^$*+?()[]{}|", c)) {
      break
    } else {
      out = out c
    }
  }
  return out
}
# add(p): p is a file, and each of its parents a directory.
function add(p,   i) {
  file[p] = 1
  for (i = length(p); i > 1; i--)
    if (substr(p, i, 1) == "/") dir[substr(p, 1, i - 1)] = 1
}
{
  s = stem($1)
  if (s ~ /^\/[^ ]*$/ && s !~ /\/\.\.?(\/|$)/) stems[++ns] = s
}
END {
  seed = 20261118
  nw = split("bin lib share etc conf data log cache run spool tmp db keys " \
    "certs html cgi-bin modules plugins state lock .ssh .config .cache " \
    "id_rsa authorized_keys index.html app.conf main.cf server.pem " \
    "libfoo.so libfoo.so.1 helper.py run.sh daemon worker.pid access.log " \
    "error.log messages.1 core.123 socket README", word, " ")
  for (i = 1; i <= n; i++) {
    p = stems[1 + rnd(ns)]
    sub(/\/+$/, "", p)
    k = rnd(3)
    # A stem that stops inside a name gets a suffix to that name.
    if (k > 0 && rnd(4) == 0) { p = p rnd(10); k-- }
    while (k-- > 0) p = p "/" word[1 + rnd(nw)]
    if (p != "") add(p)
  }
  for (p in dir) { print "d " p; delete file[p] }
  for (p in file) print "f " p
}
