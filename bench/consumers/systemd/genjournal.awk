# bench/consumers/systemd/genjournal.awk: writes `n` journal entries
# (awk -v n=N) in journal export format, for systemd-journal-remote. The
# generator is grep/genlog.awk's fixed-seed Park-Miller LCG, so the
# entries are the same on every machine.
function rnd(k) { seed = (seed * 16807) % 2147483647; return seed % k }
function ip() { return sprintf("%d.%d.%d.%d", 10 + rnd(190), rnd(256), rnd(256), 1 + rnd(254)) }
BEGIN {
  seed = 20261118
  nh = split("web-01 web-02 api-03 db-02 cache-05 worker-09", host, " ")
  nu = split("alice bob carol dave erin frank grace heidi admin root deploy svc", user, " ")
  ns = split("nginx sshd postgresql redis cron containerd kubelet chronyd", svc, " ")
  nd = split("sda sda1 sdb nvme0n1 nvme0n1p2 dm-0", dev, " ")
  t = 1792000000000000
  for (i = 1; i <= n; i++) {
    t += 1 + rnd(200000)
    r = rnd(100)
    pid = 100 + rnd(60000)
    prio = 6
    if (r < 30) {
      id = "sshd"
      a = rnd(10)
      if (a < 6) msg = sprintf("Accepted publickey for %s from %s port %d ssh2: ED25519 SHA256:%08x", user[1 + rnd(nu)], ip(), 1024 + rnd(60000), rnd(2147483647))
      else if (a < 8) { msg = sprintf("Failed password for invalid user %s from %s port %d ssh2", user[1 + rnd(nu)], ip(), 1024 + rnd(60000)); prio = 5 }
      else msg = sprintf("pam_unix(sshd:session): session closed for user %s", user[1 + rnd(nu)])
    } else if (r < 55) {
      id = "systemd"; pid = 1
      s = svc[1 + rnd(ns)]
      a = rnd(20)
      if (a < 8) msg = sprintf("Started %s.service - %s daemon.", s, s)
      else if (a < 15) msg = sprintf("Stopping %s.service - %s daemon...", s, s)
      else if (a < 19) msg = sprintf("%s.service: Deactivated successfully.", s)
      else { msg = sprintf("%s.service: Main process exited, code=exited, status=%d/FAILURE", s, 1 + rnd(3)); prio = 3 }
    } else if (r < 75) {
      id = "kernel"; pid = 0
      a = rnd(10)
      if (a < 5) msg = sprintf("audit: type=1400 audit(%d.%03d:%d): apparmor=\"ALLOWED\" operation=\"open\" pid=%d", 1792000000 + rnd(9999999), rnd(1000), rnd(99999), 100 + rnd(60000))
      else if (a < 8) msg = sprintf("EXT4-fs (%s): mounted filesystem with ordered data mode. Quota mode: none.", dev[1 + rnd(nd)])
      else if (a < 9) { msg = sprintf("I/O error, dev %s, sector %d op 0x0:(READ) flags 0x0 phys_seg 1 prio class 2", dev[1 + rnd(nd)], rnd(2147483647)); prio = 3 }
      else msg = sprintf("[UFW BLOCK] IN=eth0 OUT= SRC=%s DST=%s PROTO=TCP SPT=%d DPT=%d", ip(), ip(), 1024 + rnd(60000), 1 + rnd(1024))
    } else {
      id = svc[1 + rnd(ns)]
      a = rnd(10)
      if (a < 6) msg = sprintf("%s - %s \"GET /api/v1/items/%d HTTP/1.1\" %d %d", ip(), user[1 + rnd(nu)], rnd(100000), (rnd(10) < 9) ? 200 : 404, rnd(65536))
      else if (a < 8) msg = sprintf("checkpoint complete: wrote %d buffers (%d.%d%%); %d WAL file(s) added", rnd(9999), rnd(100), rnd(10), rnd(4))
      else if (a < 9) { msg = sprintf("connect() failed (111: Connection refused) while connecting to upstream, client: %s", ip()); prio = 3 }
      else { msg = sprintf("Timeout waiting for lock on table %d after %d ms", rnd(1000), rnd(30000)); prio = 4 }
    }
    printf "__REALTIME_TIMESTAMP=%.0f\n__MONOTONIC_TIMESTAMP=%.0f\n_BOOT_ID=5c3e1b2d4a6f48b9a0c1d2e3f4a5b6c7\n", t, t - 1791990000000000
    printf "_HOSTNAME=%s\nSYSLOG_IDENTIFIER=%s\n_PID=%d\nPRIORITY=%d\nMESSAGE=%s\n\n", host[1 + rnd(nh)], id, pid, prio, msg
  }
}
