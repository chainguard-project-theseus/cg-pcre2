# Consumer workloads

Programs that Wolfi users actually run, timed on Wolfi's libpcre2-8 and on
cg-pcre2 (design 9). Each workload runs Wolfi's own
binary, unchanged, as a Wolfi user would. It runs once against the system
`libpcre2-8.so.0` and once with `LD_LIBRARY_PATH` pointing at a directory
that holds only cg-pcre2's library, which is how the consumer harness does it
(design 8). The numbers are therefore what swapping the library would
change, with the JIT on wherever the program turns it on.

```sh
make bench-vm PROJECT=<gcp-project>                    # the full run, both architectures, scorecard
make bench-vm PROJECT=<gcp-project> ARGS="--only php,nginx --reps 9"
make bench NAME=consumers ARGS="--only php --reps 1"   # not reportable
make bench NAME=consumers ARGS=--selftest              # the negative checks
```

`ci/bench.sh` builds cg-pcre2 and runs `run.sh` with `CG_PCRE2_LIB`,
`CG_PCRE2_ROOT` and `CG_PCRE2_BENCH_OUT` set (`bench/README.md` "Suites").
`run.sh` installs any Wolfi packages that are missing (apk, as root in the
dev container), then runs each workload's script, and prints and writes
the report. Each case is one row, with the median time (or requests per
second) on each library and cg-pcre2's speed-up. A speed-up above 1 means
cg-pcre2 is faster. The report also gives a short form of the output, which
was identical on both libraries:

```
workload  case                     unit        pcre2      cg-pcre2 speed-up  output
grep      literal                  s          0.0960     0.1270    0.76x  45032 exit 0
```

The results go to `target/remote-out/bench/consumers/consumers-<arch>.txt`
(the report) and `.tsv` (one line per case: workload, case, unit, pcre2,
cg-pcre2, speed-up, output, then every repetition's sample on pcre2 and
on cg-pcre2, comma-separated, for the scorecard's interval). Downloads, the
generated log, the Linux tree and wrk go to `target/bench/consumers`.

| argument | default | effect |
|---|---|---|
| `--only W[,W...]` | all | the workloads to run: `grep`, `git-grep`, `php`, `nginx`, `libselinux`, `systemd`, `haproxy`, `modsecurity`, `suricata`, `varnish`, `glib`, `apache2` |
| `--reps N` | `5` | timed runs per library and case; the median is reported |
| `--size MiB` | `256` | the size of the grep log (below 200 MiB is not reportable) |
| `--duration T` | `10s` | the length of each wrk run |
| `--perturb` | off | changes cg-pcre2's output before each comparison, so the run must fail with `MISMATCH` |
| `--selftest` | | the negative checks (below) |

Numbers are reportable only from `make bench-vm`, as for `make bench`
(`bench/README.md`, "Running it").

## Method

- **The swap is proved, for each program.** `ci/consumers.sh loaded`
  shows that, with `LD_LIBRARY_PATH`, the loader initializes
  `libpcre2-8.so.0` from cg-pcre2's directory and from nowhere else. A second
  check shows that without it, the system library is the one loaded.
  `measure` and `report` refuse to run in a workload where `prove` has
  not passed, so a program that never loads cg-pcre2 (an RPATH, a static
  copy) cannot report a speed.
- **Outputs must agree before anything is timed.** Each case first runs
  once on each library. The two stdouts, plus the exit status, must be
  byte-identical, or the run stops with `MISMATCH <workload> <case>` and
  exits 1. Each timed run must reproduce that output, too. For nginx, the
  output is each path in `nginx/paths.txt` with the body it got back
  (`route=N`), and those paths must reach all 50 routes.
- **Timing.** The time is the wall time of the whole command (GNU
  `date +%s%N`), with stdout going to a regular file: GNU grep treats a
  stdout of `/dev/null` as `-q`. Each library gets `--reps` timed runs.
  The libraries alternate, and which one goes first swaps from one rep to
  the next. The check runs serve as the warm-up, so the page cache holds
  the log and the tree. The median is reported. For nginx, each rep starts
  a fresh nginx on the library, runs wrk for `--duration`, stops nginx,
  and records wrk's `Requests/sec`.

## Workloads

Each workload has one script (`<workload>.sh`, which sources `lib.sh`)
and one data directory (`<workload>/`). The scripts sit at the top so
that `ci/shellcheck.sh` (`bench/*/*.sh`) lints them.

| workload | program | cases |
|---|---|---|
| `grep` | Wolfi's GNU grep (`grep` package) | `LC_ALL=C grep -P -c PATTERN log` over a generated 256 MiB service log (`grep/genlog.awk`, a fixed-seed LCG: the same bytes on every machine). The cases are in `grep/patterns.txt`: a literal, an alternation, `\b` words, a backreference and a lookbehind. |
| `git-grep` | Wolfi's git (`git`, `USE_LIBPCRE2`) | `git grep --no-index -P -c PATTERN` over the Linux 6.12 tree (86,619 files, fetched from cdn.kernel.org by URL and SHA-256). Each pattern in `git-grep/patterns.txt` runs in the C locale and in `C.UTF-8` (the `-utf8` cases), where git adds `PCRE2_UTF` and `PCRE2_MATCH_INVALID_UTF`. git uses the JIT. Each case runs with git's default of one thread per CPU (`grep.threads` unset), as Wolfi users run it, and again with `--threads=4` (the `-t4` cases): git's main thread hands files to its workers through one locked queue, and with more workers than it can feed, waking them sets git's time rather than the library's. At 4 threads, the fastest setting for both libraries in run `20261119-190149-491394e`, git grep is still limited by matching. |
| `php` | Wolfi's `php-8.5`, `php -n` (PHP's defaults, `pcre.jit=1`) | `php/bench.php CASE`, one process per case: `match` (e-mail, date and identifier validation), `replace-callback` (templating), `split` (tokenizing), `route` (50 route patterns with named groups, tried in order per path) and `compile`, where 100,000 distinct patterns defeat PHP's 4096-entry pattern cache so every call compiles. |
| `nginx` | Wolfi's `nginx-mainline`, 4 workers | wrk (4 threads, 128 connections) walks `nginx/paths.txt` (60 paths: every route plus 10 misses) against the 50 regex `location`s of `nginx/routes.txt`. Each location returns its route id. `locations` is nginx's default (`pcre_jit off`), and `locations-jit` is `pcre_jit on`. Wolfi does not package wrk, so it is built from its pinned 4.2.0 release against Wolfi's luajit and openssl. |
| `libselinux` | Wolfi's `libselinux` (`matchpathcon`, `sefcontext_compile`, and `lookup.c` linked against it) | File labeling, the `selabel_lookup` that restorecon and setfiles do for every file: the reference policy's `file_contexts` (made by `tests/consumers/libselinux/file-contexts.awk`, 5336 specs) over the paths of a generated tree of about 150,000 entries (`libselinux/genpaths.awk`, a fixed seed), each looked up with its file type after one `selabel_open`, as setfiles and `restorecon -R` do (`libselinux/lookup.c`, built against Wolfi's `libselinux`). `lookup-text` reads the text file, where libselinux compiles each regex on first use and matches per path. `lookup-bin` reads a `file_contexts.bin` that `sefcontext_compile` wrote on the same library, so each library decodes its own (a `.bin` from the other library is recompiled, ABI-002). `open-bin` runs one `matchpathcon` per path for 100 paths, as restorecon in package scripts does: each open decodes all 2670 regexes of the `.bin` (cg-pcre2's decode recompiles each from its stored pattern, ABI-002), where the text file compiles only the 31 it tries. A preloaded shim (`tests/consumers/libselinux/count.c`) checks first that text compiles and `.bin` decodes on both libraries. The output is the label of each path. setfiles itself is in `policycoreutils`, which Wolfi's public package index does not carry, so `lookup.c` makes the calls setfiles makes. |
| `systemd` | Wolfi's `journalctl` (`systemd`) | `journalctl --grep=PATTERN -o short-iso` over a generated journal of 1,000,000 entries (`systemd/genjournal.awk`, a fixed seed, written by `systemd-journal-remote`); journalctl runs `pcre2_match` on every entry's `MESSAGE`. journalctl `dlopen`s `libpcre2-8.so.0` with no `DT_NEEDED`; `prove` sees the dlopen, and the script also shows it in `LD_DEBUG=files`. The cases are in `systemd/patterns.txt`: a literal, a caseless alternation (journalctl's smart case) and a pattern with classes. |
| `haproxy` | Wolfi's `haproxy-3.4` (`USE_PCRE2_JIT`: every regex is JIT-compiled, with no switch to turn it off), 4 threads | haproxy answers each request itself with `http-request return`, and wrk (4 threads, 128 connections, built as for nginx) walks `haproxy/paths.txt` (the same 60 paths) over the 50 routes of `haproxy/routes.txt`. `acl` runs two `hdr_reg` User-Agent classifiers, then one `path_reg` ACL per route in order; `map-regm` is one `map_regm` lookup of the path whose answer carries the regex's groups. Why PCRE2: haproxy evaluates regex ACLs and maps on every request, and its pattern cache skips neither a one-pattern ACL nor `map_regm`. On libpcre2, `perf` puts about 30% of haproxy's time in PCRE2, most of it a `memset` that `pcre2_jit_match` calls. |
| `modsecurity` | Wolfi's libmodsecurity (`modsecurity`), `owasp-modsecurity-crs-4` at its default paranoia level 1, `modsecurity-config`'s recommended configuration with `SecRuleEngine On` | Wolfi has no nginx connector module, so `modsecurity/driver.c`, built against the packaged library, sends each request through a transaction as a connector does, and prints its status and the ids of the rules that logged. `benign` and `attacks` are 3,000 requests each from `modsecurity/genreq.awk` (a fixed-seed LCG): shop traffic, and the same with SQL, XSS, traversal, shell, PHP and Java payloads. Why PCRE2: the CRS's `@rx` rules run, JIT-compiled, over every argument and header of every request. On libpcre2, `perf` puts about 10% of the time in PCRE2; libmodsecurity's own rule walking, copying and allocation take the rest. |
| `suricata` | Suricata 8.0.4 (Wolfi's version), built from its pinned release: Wolfi does not package it | `suricata/http.rules`: 40 ET-style signatures, each a content prefilter plus a `pcre` on an HTTP buffer (URI, headers, cookie, bodies), which Suricata runs on every buffer whose content matched. `suricata/gen.py` (a fixed-seed LCG) writes the capture, 40,000 HTTP sessions, and adds `noalert` copies of every rule, each pcre told apart by a `(?#cN)` comment, so that the rule set is big, like a real one, while the alerts stay the 40 rules'. `pcap` is `suricata -r` with 100 copies (4,040 rules), comparing the sorted `fast.log`; every rule must fire. `rules-load` is `suricata -T` with 1,000 copies (40,040 rules, about ET Open's size): start-up and rule reload, where every keyword's options are parsed with a regex and every pcre is compiled and JIT-compiled. |
| `varnish` | Wolfi's `varnish` (`pcre2_jit_compilation` on) | wrk (4 threads, 128 connections) walks `varnish/requests.txt` (72 requests with varied User-Agent, Cookie and Accept-Language) against `varnish/bench.vcl`, whose `vcl_recv` does the per-request regex work of a typical VCL: `regsub`/`regsuball` URL and cookie clean-up, `~` device and language detection and 20 `~` routes, answered from `vcl_synth`. `recv` compares each request's answer (route, device, language, normalized URL and cookie) first. wrk is built as for nginx. |
| `glib` | Wolfi's `glib` (`libglib-2.0`), through `glib/bench.c`, a driver built against Wolfi's `glib-dev`: Wolfi ships no command-line program whose time GRegex dominates | On each line of a generated log (a fixed-seed LCG), one subject per line: `match`, five patterns compiled with `G_REGEX_OPTIMIZE` (the JIT), every match walked with `g_regex_match` and `g_match_info_next` and every group fetched (200,000 lines); `replace`, `g_regex_replace` with numbered and named back-references (GLib's default flags: no JIT; 400,000 lines); `split-simple`, `g_regex_split_simple`, which compiles on every call (100,000 lines). Each prints its counts and an FNV-1a hash of what it matched or produced. GRegex is how every GLib program matches, and these are its three entry points. |
| `apache2` | Wolfi's `apache2` (httpd, event MPM, 4 x 64 threads) | wrk (4 threads, 128 connections) walks `apache2/paths.txt` (67 paths: every route plus misses) against the 50 `RewriteRule`s and 7 `RewriteCond`s of `apache2/rules.txt` and 10 `<LocationMatch>` sections; each rule rewrites to a file holding its route id. `rewrite` has the rules in `httpd.conf` (compiled once); `htaccess` has them in an `.htaccess` file, which httpd reads and compiles on every request. mod_rewrite is where httpd spends its PCRE2 time. Wolfi's httpd has `DT_RPATH /usr/lib`, which wins over `LD_LIBRARY_PATH`, so a wrapper preloads cg-pcre2 instead (`LD_PRELOAD`); each run checks every httpd process maps the intended library. wrk is built as for `nginx`. |

## The negative checks

`run.sh --selftest` (`make bench NAME=consumers ARGS=--selftest`) checks
the following:

- an unknown workload, a bad `--reps` and an unknown option are refused;
- `--only grep --size 4 --reps 1 --perturb` fails with
  `MISMATCH grep literal`: an output that differs between the libraries
  fails the run;
- the same run without `--perturb` passes, reports all five grep cases,
  and its `prove` shows cg-pcre2 loaded with `LD_LIBRARY_PATH` and
  libpcre2 without;
- a workload that skips `prove` fails at its first `measure` or `report`
  and writes no result.

## Consumer benchmark scorecard

`scorecard.sh` gives every case of the results a verdict against the
release bar, which every port
shares. The ratio is the speed-up column: cg-pcre2 over
libpcre2, with the JIT on wherever the program turns it on.

| ratio | verdict |
|---|---|
| 0.95x or better | pass |
| 0.90x to 0.95x, listed in `exceptions.txt` with an open issue | exception |
| below 0.90x, or 0.90x to 0.95x without an exception | block |

The target is 1.00x or better, with a margin over the run's noise. A
median alone cannot show that margin: the same case can read 0.99x in one
run and 1.00x in the next. So each row also gives a 95% interval on the
ratio, from the samples of every repetition. The interval is a bootstrap:
the scorecard redraws each library's samples, with replacement, 2,000
times, takes the ratio of the redrawn medians each time, and keeps the
middle 95% of those ratios. Its seed is fixed, so the same results always
give the same interval, on any awk. Against the target and a noise band
(`--band`, 2% by default, provisional until a variance study sets it):

| the 95% interval | target |
|---|---|
| wholly above 1.00x by more than the band | met |
| wholly within the band around 1.00x | within noise |
| wholly below 1.00x by more than the band | below |
| none of these | unclear: this run cannot tell |

Only `met` shows a case faster with a margin. A case short of the target
does not hold the release, but it is work to do; the release verdict
above uses the median ratio. Results from before the samples were kept
(no TSV columns 8 and 9) get no interval, and their target is `met` or
`below` by the median alone.

Each run prints this architecture's scorecard (`scorecard-<arch>.md`). The
release verdict needs both builders' results:

```sh
sh bench/consumers/scorecard.sh arm64/consumers-aarch64.tsv amd64/consumers-x86_64.tsv
```

It exits 0 and prints **READY** only when no case blocks on either
architecture. It also names exceptions whose case now passes (remove them)
and exceptions for cases that are not in the results. `--selftest` checks
its verdicts on planted results; `run.sh --selftest` runs it too.

## Baseline

The consumer benchmarks on the bench VMs (`make bench-vm`, run
`20261207-234104-fb5147e`): main `fb5147e4`, `--reps 5`, a 256 MiB log,
10 s of wrk. Both VMs were spot VMs in us-central1-a, and neither was
preempted:

- **aarch64:** `c4a-standard-16`, Arm Neoverse-V2 (part `0xd4f`), kernel
  7.0.0-1021-gcp;
- **x86_64:** `c4-standard-16`, Intel Xeon Platinum 8581C, kernel
  7.0.0-1021-gcp.

The consumer benchmark scorecard is **NOT READY**: 40 cases pass and 6
block on each architecture, with no exceptions listed. Against the 1.00x
target, aarch64 has 22 met, 1 within noise, 6 below and 17 unclear, and
x86_64 has 24 met, 6 within noise, 7 below and 9 unclear (2% band,
provisional). 21 of the 46 cases meet the target on both
architectures. Every other case is below, with its open work. Each cell is
the ratio, its 95% interval and the target verdict:

| case | aarch64 | x86_64 | open work |
|---|---|---|---|
| php `match` | 0.85x (0.85x to 0.94x, below, block) | 0.69x (0.68x to 0.71x, below, block) | per-call cost: the route's fixed checks run on every call, and a match data costs about 800 instructions against libpcre2's 140 |
| php `split` | 0.72x (0.71x to 0.73x, below, block) | 0.71x (0.70x to 0.73x, below, block) | `preg_split` tokenizing |
| libselinux `open-bin` | 0.75x (0.75x to 0.77x, below, block) | 0.90x (0.89x to 0.92x, below, block) | each `selabel_open` of `file_contexts.bin` recompiles every regex (ABI-002), as the serialized stream carries no compiled program |
| php `replace-callback` | 0.88x (0.87x to 0.90x, below, block) | 0.81x (0.80x to 0.86x, below, block) | `preg_replace_callback` templating, with php `match`'s per-call cost |
| suricata `pcap` | 0.81x (0.80x to 0.84x, below, block) | 1.07x (1.06x to 1.10x, met) | the dense route is memory-bound when each call reaches a cold pattern |
| suricata `rules-load` | 0.85x (0.77x to 0.87x, below, block) | 0.86x (0.85x to 0.89x, below, block) | almost all of the rules' pcres miss the direct emits and cost 2 to 3 times as much on the IR path |
| php `route` | 1.14x (1.13x to 1.16x, met) | 0.89x (0.87x to 0.91x, below, block) | the route's fixed checks run on every call |
| git grep `include-lookbehind-utf8` | 0.96x (0.94x to 1.01x, unclear) | 0.98x (0.97x to 1.01x, unclear) | no clear margin over 1.00x yet |
| apache2 `rewrite` | 0.97x (0.95x to 1.01x, unclear) | 0.97x (0.97x to 0.99x, unclear) | `mod_rewrite` rules per request |
| git grep `export-symbol-utf8-t4` | 0.97x (0.94x to 0.99x, unclear) | 0.99x (0.97x to 1.02x, unclear) | no clear margin over 1.00x yet |
| git grep `include-lookbehind-utf8-t4` | 0.97x (0.94x to 0.99x, unclear) | 0.99x (0.97x to 1.02x, unclear) | no clear margin over 1.00x yet |
| git grep `ops-struct-utf8` | 0.98x (0.97x to 1.01x, unclear) | 0.97x (0.66x to 1.68x, unclear) | no clear margin over 1.00x yet |
| systemd `literal` | 0.97x (0.96x to 1.00x, unclear) | 0.97x (0.96x to 0.98x, below) | `journalctl --grep` |
| git grep `export-symbol-utf8` | 0.98x (0.97x to 1.00x, unclear) | 1.00x (0.98x to 1.02x, within noise) | no clear margin over 1.00x yet |
| git grep `include-lookbehind` | 0.98x (0.97x to 1.01x, unclear) | 1.00x (0.99x to 1.02x, within noise) | no clear margin over 1.00x yet |
| git grep `ops-struct` | 0.99x (0.96x to 1.02x, unclear) | 0.98x (0.95x to 1.04x, unclear) | no clear margin over 1.00x yet |
| git grep `export-symbol` | 0.99x (0.97x to 1.02x, unclear) | 1.00x (0.99x to 1.01x, within noise) | no clear margin over 1.00x yet |
| git grep `include-lookbehind-t4` | 0.99x (0.95x to 1.03x, unclear) | 1.01x (0.99x to 1.02x, within noise) | no clear margin over 1.00x yet |
| git grep `export-symbol-t4` | 1.00x (0.97x to 1.03x, unclear) | 1.00x (0.98x to 1.02x, within noise) | no clear margin over 1.00x yet |
| git grep `non-ascii` | 1.03x (0.98x to 1.07x, unclear) | 1.00x (0.99x to 1.04x, unclear) | no clear margin over 1.00x yet |
| systemd `classes` | 1.00x (0.99x to 1.01x, within noise) | 1.00x (1.00x to 1.02x, within noise) | `journalctl --grep` |
| git grep `non-ascii-utf8` | 1.01x (0.99x to 1.03x, unclear) | 1.01x (1.00x to 1.03x, unclear) | no clear margin over 1.00x yet |
| git grep `ops-struct-utf8-t4` | 1.02x (1.00x to 1.05x, unclear) | 1.08x (1.00x to 1.11x, unclear) | no clear margin over 1.00x yet |
| git grep `ops-struct-t4` | 1.03x (0.75x to 1.09x, unclear) | 1.09x (1.07x to 1.12x, met) | no clear margin over 1.00x yet |
| varnish `recv` | 1.04x (1.01x to 1.08x, unclear) | 1.21x (1.20x to 1.25x, met) | no clear margin over 1.00x yet |

The libselinux `lookup-text` and `lookup-bin` blocks of the 2026-12-07
run (`20261207-175204-b0f821a`, main `b0f821a7`), which followed Wolfi's
libselinux 3.12, are gone: keeping the gate's lead under
`PCRE2_EXTRA_MATCH_LINE` and growing a match data's pattern cache for
thousands of patterns bring them to 1.27x to 1.38x. apache2 `htaccess`
meets the target on both architectures since a thread looks up its
compile cache's front before the cache's lock.

The same run's peak memory verdict is **MEMORY OVER THE BAR**: 24 cases
are above 1.25x of libpcre2 (13 on aarch64, 11 on x86_64), and
`memory-exceptions.txt` lists none. Gate 13 tracks them. Each cell
is cg-pcre2's median peak RSS over libpcre2's; a dash is within the bar:

| case | aarch64 | x86_64 | cause |
|---|---|---|---|
| libselinux `lookup-text` | 13.41x | 14.77x | a compiled pattern keeps about 10 times libpcre2's heap, and libselinux 3.12 shares match data |
| libselinux `lookup-bin` | 6.03x | 6.35x | a compiled pattern keeps about 10 times libpcre2's heap, and libselinux 3.12 shares match data |
| apache2 `rewrite` | 1.29x | 4.69x | per-thread search caches and library text |
| apache2 `htaccess` | 1.68x | 3.37x | per-thread search caches and library text |
| nginx `locations` | 1.72x | 1.62x | per-thread search caches and library text |
| modsecurity `attacks` | 1.69x | 1.70x | a compiled pattern keeps about 10 times libpcre2's heap |
| modsecurity `benign` | 1.62x | 1.61x | a compiled pattern keeps about 10 times libpcre2's heap |
| nginx `locations-jit` | 1.62x | 1.59x | per-thread search caches and library text |
| php `compile` | 1.55x | 1.51x | a compiled pattern keeps about 10 times libpcre2's heap |
| suricata `pcap` | 1.49x | 1.51x | a compiled pattern keeps about 10 times libpcre2's heap |
| suricata `rules-load` | 1.39x | 1.43x | a compiled pattern keeps about 10 times libpcre2's heap |
| haproxy `map-regm` | 1.33x | - | per-thread search caches and library text |
| haproxy `acl` | 1.26x | - | per-thread search caches and library text |

The earlier runs: `20261118-180921-ff9fddf` (main `b95e1c5`) and
`20261119-160546-a19e03e` (main `b9b1f82`) blocked 15 and then 10
(aarch64) and 8 (x86_64) cases, without intervals.
`20261120-154026-db4c4a0` (main `2b8b230`) blocked 6 on each
architecture, and `20261204-211536-ffd309c` (main `ffd309c3`) and
`20261207-175204-b0f821a` (main `b0f821a7`) 8.

### git grep and its threads

git grep's main thread walks the tree and hands each file to its worker
threads through one queue guarded by one lock. When the workers finish
their files faster than the main thread can hand out new ones, they go to
sleep, and the main thread then wakes one for almost every file it
queues. The main thread then sets git grep's time. A library that matches
faster leaves its workers asleep more often, so git spends more time
waking them. The measurements, all on the bench VMs with main plus this
suite in the C locale:

- **Thread scaling** (run `20261119-190149-491394e`, `non-ascii` and
  `ops-struct` at several `--threads` settings): 4 threads was the
  fastest setting for both libraries, and there cg-pcre2 led by 1.05x to
  1.20x. From 4 threads to 8, cg-pcre2 got about 50% slower and
  libpcre2 about 25%.
- **Time inside the library at 8 threads** (runs `20261119-193408-ad7ba38`
  on aarch64 and `20261119-192902-ad7ba38` on x86_64): an `LD_PRELOAD`
  shim timed every `pcre2_jit_match` call, and the kernel's per-process
  counters gave the voluntary context switches. Both libraries made the
  same number of calls. cg-pcre2 spent 91 ms to 160 ms in them, summed
  over the 8 threads, against libpcre2's 300 ms to 986 ms, and its runs
  had 1.7 to 2.8 times as many voluntary context switches.
- **Slowing cg-pcre2 down on purpose** (run `20261119-194310-dd4f000`): the
  shim delayed each cg-pcre2 call by 0.5 ns per byte scanned, about
  libpcre2's own cost. git grep then ran as fast as on libpcre2, or
  faster, in all four cases.

So the workload's second set of cases runs `--threads=4` (the `-t4`
cases), and the default-thread cases stay, as users run git grep. The
first run of the second set used 8 threads, `20261119-184151-22ceb37`
(main `745911f`, `--only git-grep --reps 9`); its table is kept here as
the evidence (times are median seconds, libpcre2 / cg-pcre2, and the
scorecard's truncated ratio):

| case | aarch64 | x86_64 |
|---|---|---|
| `non-ascii` | 0.5601 / 0.5448, 1.02x | 0.5955 / 0.5862, 1.01x |
| `non-ascii-t8` | 0.4357 / 0.5256, 0.82x | 0.4349 / 0.5039, 0.86x |
| `non-ascii-utf8` | 0.5644 / 0.5525, 1.02x | 0.5977 / 0.5879, 1.01x |
| `non-ascii-utf8-t8` | 0.4295 / 0.5280, 0.81x | 0.4404 / 0.5147, 0.85x |
| `ops-struct` | 0.5404 / 0.5360, 1.00x | 0.5620 / 0.5729, 0.98x |
| `ops-struct-t8` | 0.4342 / 0.5019, 0.86x | 0.3894 / 0.4719, 0.82x |
| `ops-struct-utf8` | 0.5376 / 0.5380, 0.99x | 0.5596 / 0.5676, 0.98x |
| `ops-struct-utf8-t8` | 0.4157 / 0.4442, 0.93x | 0.3859 / 0.4203, 0.91x |
| `export-symbol` | 0.5496 / 0.5527, 0.99x | 0.5871 / 0.5863, 1.00x |
| `export-symbol-t8` | 0.5261 / 0.5203, 1.01x | 0.4771 / 0.4833, 0.98x |
| `export-symbol-utf8` | 0.5590 / 0.5594, 0.99x | 0.5871 / 0.5856, 1.00x |
| `export-symbol-utf8-t8` | 0.5208 / 0.5114, 1.01x | 0.4817 / 0.4762, 1.01x |
| `include-lookbehind` | 0.6051 / 0.6106, 0.99x | 0.6540 / 0.6546, 0.99x |
| `include-lookbehind-t8` | 0.5648 / 0.5700, 0.99x | 0.5234 / 0.5326, 0.98x |
| `include-lookbehind-utf8` | 0.6048 / 0.6114, 0.98x | 0.6547 / 0.6507, 1.00x |
| `include-lookbehind-utf8-t8` | 0.5593 / 0.5687, 0.98x | 0.5022 / 0.5136, 0.97x |

The first run with the `-t4` cases is `20261119-210023-0a67142` (main
`6dff626` plus this suite, `--only git-grep --reps 9`, neither VM
preempted). Its scorecard gives 16 pass and no block on each
architecture. Each cell is the ratio, its 95% interval and the target
verdict (2% band, provisional):

| case | aarch64 | x86_64 |
|---|---|---|
| `export-symbol` | 0.98x (0.96x to 1.02x, unclear) | 1.01x (0.76x to 1.07x, unclear) |
| `export-symbol-t4` | 0.97x (0.95x to 1.01x, unclear) | 0.99x (0.98x to 1.01x, within noise) |
| `export-symbol-utf8` | 0.98x (0.95x to 1.02x, unclear) | 1.00x (0.99x to 1.03x, unclear) |
| `export-symbol-utf8-t4` | 0.98x (0.97x to 1.03x, unclear) | 0.99x (0.96x to 1.01x, unclear) |
| `ops-struct` | 0.98x (0.97x to 1.01x, unclear) | 0.97x (0.94x to 0.99x, unclear) |
| `ops-struct-t4` | 1.06x (1.05x to 1.09x, met) | 1.07x (1.05x to 1.10x, met) |
| `ops-struct-utf8` | 1.00x (0.98x to 1.01x, within noise) | 0.98x (0.97x to 1.00x, unclear) |
| `ops-struct-utf8-t4` | 1.05x (1.02x to 1.07x, met) | 1.06x (1.05x to 1.08x, met) |
| `include-lookbehind` | 0.98x (0.97x to 1.00x, unclear) | 1.00x (0.99x to 1.01x, within noise) |
| `include-lookbehind-t4` | 0.99x (0.98x to 1.02x, within noise) | 1.02x (1.00x to 1.05x, unclear) |
| `include-lookbehind-utf8` | 0.99x (0.97x to 1.01x, unclear) | 1.00x (0.99x to 1.02x, within noise) |
| `include-lookbehind-utf8-t4` | 0.98x (0.96x to 1.01x, unclear) | 1.01x (0.97x to 1.03x, unclear) |
| `non-ascii` | 1.01x (1.00x to 1.04x, unclear) | 1.02x (1.01x to 1.05x, unclear) |
| `non-ascii-t4` | 1.22x (1.18x to 1.25x, met) | 1.20x (1.18x to 1.22x, met) |
| `non-ascii-utf8` | 1.00x (0.99x to 1.03x, unclear) | 1.01x (1.00x to 1.04x, unclear) |
| `non-ascii-utf8-t4` | 1.21x (1.19x to 1.25x, met) | 1.20x (1.18x to 1.23x, met) |

At 4 threads, `non-ascii` and `ops-struct` meet the target on both
architectures (1.05x to 1.22x), where 8 threads gave 0.81x to 0.93x.
`export-symbol` and `include-lookbehind` stay at 0.97x to 1.02x at both
thread counts, within noise or unclear against the target.

### c4a-standard-16 (Neoverse-V2), aarch64

```
consumer workloads: 2026-12-08T00:06:05Z, aarch64, nproc 16
libpcre2:  10.49 2026-09-28 jit=1 (libpcre2-8-0-10.49-r4)
cg-pcre2:     10.49 2026-09-28 (cg) jit=1
args:      workloads grep git-grep php nginx libselinux systemd haproxy modsecurity suricata varnish glib apache2, reps 5, log 256 MiB, wrk 10s
workload  case                     unit        pcre2   cg-pcre2 speed-up peak RSS  output
grep      literal                  s          0.3720     0.1359    2.74x    1.07x  44514 exit 0
grep      alternation              s          0.5796     0.1708    3.39x    1.04x  119519 exit 0
grep      words                    s          0.3764     0.1297    2.90x    1.05x  104477 exit 0
grep      backref                  s          1.2962     1.1187    1.16x    1.06x  29684 exit 0
grep      lookbehind               s          0.4384     0.3152    1.39x    1.04x  44841 exit 0
git-grep  export-symbol            s          0.5503     0.5557    0.99x    1.02x  5640 lines, sha256 2c9445d1581d
git-grep  export-symbol-t4         s          0.3272     0.3260    1.00x    1.02x  5640 lines, sha256 2c9445d1581d
git-grep  export-symbol-utf8       s          0.5540     0.5607    0.99x    1.06x  5640 lines, sha256 2c9445d1581d
git-grep  export-symbol-utf8-t4    s          0.3283     0.3383    0.97x    1.03x  5640 lines, sha256 2c9445d1581d
git-grep  ops-struct               s          0.5468     0.5498    0.99x    1.05x  98 lines, sha256 cbbd3cf7f71f
git-grep  ops-struct-t4            s          0.3496     0.3364    1.04x    0.99x  98 lines, sha256 cbbd3cf7f71f
git-grep  ops-struct-utf8          s          0.5411     0.5483    0.99x    1.11x  98 lines, sha256 cbbd3cf7f71f
git-grep  ops-struct-utf8-t4       s          0.3593     0.3490    1.03x    1.03x  98 lines, sha256 cbbd3cf7f71f
git-grep  include-lookbehind       s          0.6104     0.6183    0.99x    1.00x  37984 lines, sha256 aab2fe1b2b94
git-grep  include-lookbehind-t4    s          0.3853     0.3871    1.00x    1.03x  37984 lines, sha256 aab2fe1b2b94
git-grep  include-lookbehind-utf8  s          0.6071     0.6268    0.97x    1.05x  37984 lines, sha256 aab2fe1b2b94
git-grep  include-lookbehind-utf8-t4 s          0.3829     0.3943    0.97x    1.03x  37984 lines, sha256 aab2fe1b2b94
git-grep  non-ascii                s          0.5668     0.5491    1.03x    0.93x  4014 lines, sha256 6e4dbf39dd8e
git-grep  non-ascii-t4             s          0.4117     0.3274    1.26x    0.98x  4014 lines, sha256 6e4dbf39dd8e
git-grep  non-ascii-utf8           s          0.5629     0.5556    1.01x    0.94x  4011 lines, sha256 00ed57085b38
git-grep  non-ascii-utf8-t4        s          0.4108     0.3263    1.26x    0.98x  4011 lines, sha256 00ed57085b38
php       match                    s          1.0156     1.1810    0.86x    1.11x  7809000 exit 0
php       replace-callback         s          0.5342     0.6040    0.88x    1.07x  144833400 98110191f539f05e84ca20ef776570
php       split                    s          0.6481     0.8982    0.72x    1.15x  14400000 exit 0
php       route                    s          1.0572     0.9211    1.15x    1.25x  9553620 exit 0
php       compile                  s          0.5639     0.4762    1.18x    1.55x  4300000 exit 0
nginx     locations                req/s   492039.28  535832.71    1.09x    1.71x  50 routes, 60 lines, sha256 3fefa23bcdc7
nginx     locations-jit            req/s   269642.68  604046.28    2.24x    1.62x  50 routes, 60 lines, sha256 3fefa23bcdc7
libselinux lookup-text              s          0.9568     0.6924    1.38x   13.41x  134044 lines, sha256 fc67879b6494
libselinux lookup-bin               s          0.9525     0.6922    1.38x    6.03x  134044 lines, sha256 fc67879b6494
libselinux open-bin                 s          0.2271     0.3001    0.76x    0.68x  101 lines, sha256 8e9a8dddb17d
systemd   literal                  s          0.9985     1.0240    0.98x    1.01x  25016 lines, sha256 446f61e3b1e4
systemd   caseless-alternation     s          1.6519     1.4383    1.15x    1.00x  129649 lines, sha256 5381047b27b5
systemd   classes                  s          1.1802     1.1754    1.00x    1.00x  59942 lines, sha256 58ef552d88e4
haproxy   acl                      req/s   168884.21  255032.20    1.51x    1.26x  50 routes, 60 lines, sha256 660b56f3fde0
haproxy   map-regm                 req/s   236407.89  389931.15    1.65x    1.32x  50 routes, 60 lines, sha256 ba215813852b
modsecurity benign                   s          3.1966     2.8402    1.13x    1.62x  3001 lines, sha256 ce3ccb873d0a
modsecurity attacks                  s          3.4120     3.1282    1.09x    1.69x  3001 lines, sha256 615647d27f92
suricata  pcap                     s          1.0702     1.3095    0.82x    1.49x  30905 lines, sha256 3b0d4c5c3d1a
suricata  rules-load               s          0.9431     1.1052    0.85x    1.39x  3 lines, sha256 580dae366577
varnish   recv                     req/s   367587.48  384237.25    1.05x    1.01x  21 routes, 72 lines, sha256 60098396640d
glib      match                    s          1.3322     1.0886    1.22x    1.06x  7 lines, sha256 78edeb72e820
glib      replace                  s          1.8203     1.6157    1.13x    1.02x  5 lines, sha256 b98739e3b8b2
glib      split-simple             s          1.1704     0.5278    2.22x    1.08x  3 lines, sha256 7e0d90ea10bc
apache2   rewrite                  req/s   182754.27  178899.97    0.98x    1.29x  50 routes, 67 lines, sha256 4a0066f105a5
apache2   htaccess                 req/s    71622.11   74607.56    1.04x    1.68x  50 routes, 67 lines, sha256 8f9346cb0f0e
pcre2: Wolfi libpcre2-8 (JIT where the program uses it); speed-up: cg-pcre2 over pcre2, >1 is faster
peak RSS: cg-pcre2's median peak resident memory over pcre2's, >1 uses more (scorecard.sh has the KiB)
```

### c4-standard-16 (Xeon Platinum 8581C), x86_64

```
consumer workloads: 2026-12-08T00:06:56Z, x86_64, nproc 16
libpcre2:  10.49 2026-09-28 jit=1 (libpcre2-8-0-10.49-r4)
cg-pcre2:     10.49 2026-09-28 (cg) jit=1
args:      workloads grep git-grep php nginx libselinux systemd haproxy modsecurity suricata varnish glib apache2, reps 5, log 256 MiB, wrk 10s
workload  case                     unit        pcre2   cg-pcre2 speed-up peak RSS  output
grep      literal                  s          0.3422     0.1499    2.28x    1.08x  44514 exit 0
grep      alternation              s          0.5829     0.1584    3.68x    1.06x  119519 exit 0
grep      words                    s          0.3586     0.1229    2.92x    1.07x  104477 exit 0
grep      backref                  s          1.6238     1.5001    1.08x    1.07x  29684 exit 0
grep      lookbehind               s          0.4211     0.3372    1.25x    1.06x  44841 exit 0
git-grep  export-symbol            s          0.5295     0.5266    1.01x    1.00x  5640 lines, sha256 2c9445d1581d
git-grep  export-symbol-t4         s          0.3395     0.3367    1.01x    1.08x  5640 lines, sha256 2c9445d1581d
git-grep  export-symbol-utf8       s          0.5317     0.5310    1.00x    1.05x  5640 lines, sha256 2c9445d1581d
git-grep  export-symbol-utf8-t4    s          0.3362     0.3382    0.99x    1.05x  5640 lines, sha256 2c9445d1581d
git-grep  ops-struct               s          0.5120     0.5212    0.98x    1.01x  98 lines, sha256 cbbd3cf7f71f
git-grep  ops-struct-t4            s          0.3658     0.3346    1.09x    1.02x  98 lines, sha256 cbbd3cf7f71f
git-grep  ops-struct-utf8          s          0.5138     0.5251    0.98x    1.08x  98 lines, sha256 cbbd3cf7f71f
git-grep  ops-struct-utf8-t4       s          0.3908     0.3610    1.08x    1.09x  98 lines, sha256 cbbd3cf7f71f
git-grep  include-lookbehind       s          0.5823     0.5801    1.00x    1.02x  37984 lines, sha256 aab2fe1b2b94
git-grep  include-lookbehind-t4    s          0.3727     0.3689    1.01x    1.00x  37984 lines, sha256 aab2fe1b2b94
git-grep  include-lookbehind-utf8  s          0.5798     0.5877    0.99x    1.02x  37984 lines, sha256 aab2fe1b2b94
git-grep  include-lookbehind-utf8-t4 s          0.3763     0.3797    0.99x    1.02x  37984 lines, sha256 aab2fe1b2b94
git-grep  non-ascii                s          0.5362     0.5338    1.00x    0.97x  4014 lines, sha256 6e4dbf39dd8e
git-grep  non-ascii-t4             s          0.4353     0.3377    1.29x    1.01x  4014 lines, sha256 6e4dbf39dd8e
git-grep  non-ascii-utf8           s          0.5335     0.5235    1.02x    0.99x  4011 lines, sha256 00ed57085b38
git-grep  non-ascii-utf8-t4        s          0.4171     0.3415    1.22x    0.98x  4011 lines, sha256 00ed57085b38
php       match                    s          1.0088     1.4589    0.69x    1.15x  7809000 exit 0
php       replace-callback         s          0.5948     0.7318    0.81x    1.16x  144833400 98110191f539f05e84ca20ef776570
php       split                    s          0.7198     1.0037    0.72x    1.14x  14400000 exit 0
php       route                    s          0.7873     0.8781    0.90x    1.24x  9553620 exit 0
php       compile                  s          0.8013     0.5116    1.57x    1.51x  4300000 exit 0
nginx     locations                req/s   527071.74  562769.53    1.07x    1.62x  50 routes, 60 lines, sha256 3fefa23bcdc7
nginx     locations-jit            req/s   311936.15  612331.82    1.96x    1.58x  50 routes, 60 lines, sha256 3fefa23bcdc7
libselinux lookup-text              s          0.9512     0.7475    1.27x   14.76x  134044 lines, sha256 fc67879b6494
libselinux lookup-bin               s          0.9645     0.7423    1.30x    6.35x  134044 lines, sha256 fc67879b6494
libselinux open-bin                 s          0.3072     0.3410    0.90x    0.68x  101 lines, sha256 8e9a8dddb17d
systemd   literal                  s          1.1155     1.1434    0.98x    1.00x  25016 lines, sha256 446f61e3b1e4
systemd   caseless-alternation     s          1.8358     1.5764    1.16x    1.01x  129649 lines, sha256 5381047b27b5
systemd   classes                  s          1.3205     1.3077    1.01x    1.01x  59942 lines, sha256 58ef552d88e4
haproxy   acl                      req/s   182887.27  273213.74    1.49x    1.23x  50 routes, 60 lines, sha256 660b56f3fde0
haproxy   map-regm                 req/s   266329.63  444408.88    1.67x    1.22x  50 routes, 60 lines, sha256 ba215813852b
modsecurity benign                   s          3.9707     3.6985    1.07x    1.61x  3001 lines, sha256 ce3ccb873d0a
modsecurity attacks                  s          4.2764     4.0228    1.06x    1.69x  3001 lines, sha256 615647d27f92
suricata  pcap                     s          2.2431     2.0779    1.08x    1.50x  30905 lines, sha256 3b0d4c5c3d1a
suricata  rules-load               s          1.4140     1.6273    0.87x    1.42x  3 lines, sha256 580dae366577
varnish   recv                     req/s   253699.21  309494.18    1.22x    1.05x  21 routes, 72 lines, sha256 60098396640d
glib      match                    s          1.3161     1.1815    1.11x    1.06x  7 lines, sha256 78edeb72e820
glib      replace                  s          2.1236     1.8470    1.15x    1.03x  5 lines, sha256 b98739e3b8b2
glib      split-simple             s          1.2950     0.5821    2.22x    1.08x  3 lines, sha256 7e0d90ea10bc
apache2   rewrite                  req/s   194400.27  190464.80    0.98x    4.68x  50 routes, 67 lines, sha256 4a0066f105a5
apache2   htaccess                 req/s    52768.06   64352.78    1.22x    3.37x  50 routes, 67 lines, sha256 8f9346cb0f0e
pcre2: Wolfi libpcre2-8 (JIT where the program uses it); speed-up: cg-pcre2 over pcre2, >1 is faster
peak RSS: cg-pcre2's median peak resident memory over pcre2's, >1 uses more (scorecard.sh has the KiB)
```

## Peak memory

Speed is not the only cost a consumer pays for the swap: the
release checks' gate 13 also asks that each case uses no
more than 1.25 times libpcre2's peak resident memory (RSS), with any case
above that handled like a speed exception. So every case also records its
peak RSS on each library, in the same timed runs as its speed:

- **A case timed by `measure`** (grep, git-grep, php, libselinux,
  systemd, modsecurity, suricata, glib) runs each timed command under
  `peakrss.c`. That small program starts the command, waits for it and
  writes the command's `ru_maxrss` from `wait4`: the peak RSS of the
  largest process among the command and the descendants it waited for
  (a `sh -c` wrapper, `xargs`'s children). It costs one more fork and
  exec per run, the same on both libraries.
- **A server case** (nginx, haproxy, varnish, apache2) reads `VmHWM`, the
  peak RSS, of the server's main process and every process under it,
  after each wrk run and before the server stops (`lib.sh`'s `hwm`), and
  takes the largest: the busiest worker's peak, the same measure as
  `peakrss`'s. A sum would count the library's shared pages (its text,
  the copy-on-write pages from before the fork) once per process, and
  add peaks that happened at different times.

`report` writes each library's median over the timed runs to TSV columns
10 and 11, in whole KiB, and the report's `peak RSS` column gives cg-pcre2's
over libpcre2's. The scorecard adds a peak memory table per architecture:

| ratio (cg-pcre2's peak RSS over libpcre2's, rounded up) | verdict |
|---|---|
| 1.25x or less | **within** the bar |
| above 1.25x, listed in `memory-exceptions.txt` with an open issue | **exception** |
| above 1.25x, not listed | **over** |
| no columns 10 and 11 (a TSV from before this) | **no data** |

Its last line is the memory verdict: **MEMORY WITHIN THE BAR**,
**MEMORY OVER THE BAR** or **MEMORY NOT MEASURED**. It does not change
the scorecard's exit status, which stays the speed verdict (gate 5).
`memory-exceptions.txt` takes the same lines as `exceptions.txt`
(`WORKLOAD CASE ARCH|* #ISSUE REASON`), and the scorecard reports its
stale and unused lines the same way.

The ratio compares the whole program, so a program whose own memory is
large (a journal, a rule set, a cache) hides a library's difference
inside it. That is what a user of the program sees, and so what the bar
is about; the microbenchmarks (`bench/README.md`) are the place to look at
the library alone.
