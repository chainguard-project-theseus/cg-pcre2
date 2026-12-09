# The registry suite

The per-call cost of finding a code object's compiled pattern
(`code.rs`: the registry, a match data's held pattern and each
thread's cache), in the consumer call patterns that showed it on C4A arm64:

| workload | call pattern |
|---|---|
| `php` | PHP 8.4's `preg_split`: one JIT-compiled code object, one reused match data, `pcre2_jit_match` from advancing start offsets over a 10 KB subject with `(\s+\|[{}()\[\];,=>.$-])` |
| `haproxy-miss` | HAProxy's `path_reg` ACLs (`regex_exec2`): 16 threads share 50 JIT-compiled patterns like `^/api/v1/orders/[0-9]+$`; each try is `pcre2_match_data_create_from_pattern`, `pcre2_jit_match` and `pcre2_match_data_free`; the path matches none, so 50 tries per request |
| `haproxy-hit` | the same, request *i*'s path matching pattern *i* mod 50 (tried in order, stopping at the match) |
| `haproxy-reuse-miss`, `haproxy-reuse-hit` | the HAProxy pair, each thread matching with one match data of its own for every call (`pcre2_jit_match`), as HAProxy 3.4 keeps one per thread |
| `varnish-miss`, `varnish-hit` | Varnish's `req.url ~` (VRE): as the HAProxy pair, the patterns not JIT-compiled and each try `pcre2_match` on a match data made from the pattern |
| `grep` | GNU grep -P: one JIT-compiled pattern, one match data, a `pcre2_jit_match` per line of a generated log |
| `php-router` | a PHP router: 60 JIT-compiled patterns tried in order on PHP's one match data, request *i*'s path matching pattern *i* mod 60 |
| `crs` | ModSecurity's CRS (libmodsecurity's `Regex::search`): 50 JIT-compiled unanchored, case-insensitive rules, each run with `pcre2_match` on a 1 KB request text that none matches, a match data made per call |

The value is ns per match call: wall time per call for `php`, and wall
time times threads over calls for the threaded workloads, so keep
`--threads` at or below the machine's cores. `--threads 1` is the
single-threaded path (Apache's prefork MPM, or one worker). The single-threaded
workloads (`php`, `grep`, `php-router`) also report instructions per
call (perf_event_open on Linux, proc_pid_rusage on macOS), which do not
move with the machine's load.

```sh
make bench NAME=registry ARGS='--reps 9'
```

`registry-bench.c` needs only `pcre2.h` and `-lpcre2-8`, so it also
builds against cg-pcre2's static library for a quick local look (numbers
from outside the bench VMs are not reportable, bench/README.md).
