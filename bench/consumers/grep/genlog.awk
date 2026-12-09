# bench/consumers/grep/genlog.awk: writes a synthetic service log of at
# least `mb` MiB (awk -v mb=N) to stdout. The generator is the
# Park-Miller LCG with a fixed seed, exact in awk's doubles, so the log is
# the same on every machine and awk for a given size.
function rnd(n) { seed = (seed * 16807) % 2147483647; return seed % n }
BEGIN {
  seed = 20261023
  nh = split("web-01 web-02 web-07 api-03 api-11 db-02 cache-05 worker-09", host, " ")
  np = split("nginx sshd api worker cron kernel postgres redis", prog, " ")
  nu = split("alice bob carol dave erin frank grace heidi admin root deploy svc", user, " ")
  nm = split("GET GET GET GET POST POST PUT DELETE HEAD", meth, " ")
  na = split("items users orders carts sessions search reports static", area, " ")
  # Messages, with their weights: the rarer items the patterns look for.
  nmsg = split("request served from the cache|40," \
    "request served by the backend|25," \
    "session refreshed for the user|10," \
    "slow query on the primary|5," \
    "upstream timed out while reading the response|3," \
    "connection refused by the upstream|2," \
    "connection reset by peer|2," \
    "host unreachable during the health check|1," \
    "failed to open the cache file|3," \
    "authentication failure for the account|2," \
    "retrying after a failed write|2," \
    "the the request was was retried|1," \
    "cannot cannot parse the header|1," \
    "worker restarted after a crash|3", m, ",")
  tot = 0
  for (i = 1; i <= nmsg; i++) {
    split(m[i], kv, "|"); msg[i] = kv[1]; tot += kv[2]; cum[i] = tot
  }
  limit = mb * 1048576
  size = 0
  t = 0
  while (size < limit) {
    t += rnd(900)
    s = int(t / 1000)
    r = rnd(tot)
    for (i = 1; cum[i] <= r; i++) ;
    st = rnd(100)
    status = st < 85 ? 200 : st < 92 ? 304 : st < 97 ? 404 : 500 + rnd(4)
    lvl = status >= 500 ? "ERROR" : (i >= 5 && i <= 11) ? "WARN" : "INFO"
    line = sprintf("2026-10-%02dT%02d:%02d:%02d.%03dZ %s %s[%d]: %s 10.%d.%d.%d user=%s method=%s path=/api/v1/%s/%d status=%d bytes=%d ms=%d msg=\"%s\"",
      1 + int(s / 86400) % 28, int(s / 3600) % 24, int(s / 60) % 60, s % 60, t % 1000,
      host[1 + rnd(nh)], prog[1 + rnd(np)], 1000 + rnd(30000), lvl,
      rnd(256), rnd(256), rnd(256), user[1 + rnd(nu)], meth[1 + rnd(nm)],
      area[1 + rnd(na)], rnd(100000), status, rnd(65536), rnd(2000), msg[i])
    print line
    size += length(line) + 1
  }
}
