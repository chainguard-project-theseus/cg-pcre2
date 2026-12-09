# Soak

A long run that shows whether cg-pcre2 keeps more and more memory, or gets
slower, the longer a program uses it. The release checks (gate 13) ask for
one: a server consumer at the benchmark's load for 4 hours, its RSS and
throughput sampled every minute; after the first hour, RSS must not keep
growing and throughput must not fall by more than the noise band. A heap
that grows means a leak or a cache without a bound.

```sh
sh ci/bench-vm.sh --project <gcp-project> --suite soak --max-run 6h   # the reportable run, both architectures
sh ci/bench-vm.sh --project <gcp-project> --suite soak -- --minutes 90 --warmup 30
make bench NAME=soak ARGS="--minutes 4 --warmup 1"   # to see it work
make bench NAME=soak ARGS=--selftest                                          # trend.sh's verdicts
```

`--max-run` must cover the soak's 4 hours, the build and the setup; the
VMs' default of 2 hours does not. `ci/bench.sh` builds cg-pcre2 and runs
`run.sh` as it runs the consumer suite (`bench/README.md`, "Suites").

## What runs

Both libraries run at the same time on one VM, each on its own half of
the CPUs, split by physical core so they share none: within a half,
nginx gets 4 CPUs, wrk 2 and the churn processes 2. Running them at once
means that whatever the machine does over the hours (another tenant,
the clock, the kernel) reaches both, so a change on both is the
machine's and a change on cg-pcre2 alone is the library's.

- **nginx**, Wolfi's, with the consumer benchmark's 50 regex locations and
  `pcre_jit off` (`bench/consumers/nginx.sh`'s `locations` case), under
  the same wrk load (4 threads, 128 connections, the same paths). wrk
  runs for 60 seconds at a time, back to back, and after each run the
  sample is its requests per second and the RSS of nginx's master and its
  four workers. nginx keeps one match data for every location, so this is
  the match data's code cache and own search caches under a server's
  load.
- **churn**, `churn.c`, a C program linked to libpcre2-8 that repeats in
  rounds the calls that fill one of the library's caches, with new
  subjects every round and new patterns where a cache keeps patterns.
  Each of its six modes runs as its own process, so a growth names its
  cache:

  | mode | what each round does | the cache it fills (design 4.6 and 5.3) |
  |---|---|---|
  | reuse | matches 600 long-lived patterns, half JIT-compiled, in turn on one match data, each against a new subject (PHP's and Apache's use) | the match data's code cache (`code::MdCache`, 512 entries, growing to 8,192) and own search caches (8), each code's cache pool |
  | dfa | searches 64 KiB of new random `a` and `b` for `a[ab]{13}d`, whose search has up to 2^14 DFA states | the lazy DFA cache, which must clear or give up rather than grow |
  | compile | compiles a new pattern, matches it 20 times past the tiering window with a match data made per call, frees both (Varnish's and HAProxy's use, compile churn) | the code table, the thread cache of resolved code (`code::local`, 256 slots), the tiering state |
  | serial | encodes 20 fixed patterns and a new one, decodes them, sizes a match data from each and matches once, frees them (libselinux's use) | a lazily decoded code's header state and its first use |
  | copy | compiles a new pattern, copies it with `memcpy`, matches on the copy and releases it with `free()`, then does the same with `pcre2_code_copy` and `pcre2_code_free` (Varnish's use) | the bytewise-copy cache (256 patterns, 16 MiB) |
  | threads | a worker thread matches the reuse patterns all along, and each round a new thread runs one reuse round and exits | the per-thread caches (`linear::local`, 4 MiB a thread), the pools' non-owner path, what a thread's exit gives back |

  Each process prints its RSS and its rounds every minute, and a hash of
  every result in round 1 and every 100th round.

Before and after the soak, each nginx answers every path, and the
answers must be the same on both libraries and the same as before. Each
churn mode's hashes must agree for every round both libraries reached.
Either difference fails the run with MISMATCH.

## The verdicts

`trend.sh` reads the samples (`samples-<arch>.tsv`: library, series,
minute, RSS in KiB, throughput) and, for each library and series, leaves
out the first hour, then compares the first hour after it with the last
hour:

- **memory**: *grows* when the last hour's highest RSS is above the first
  hour's by more than the noise band (2%) and by more than 1 MiB, else
  *no growth*.
  The report also gives the least-squares slope over every sample after
  the first hour, in KiB per hour, which shows a slow growth that the two
  windows round away.
- **throughput**: *slows* when the last hour's median is below the first
  hour's by more than the noise band, else *no slowdown*.

The run passes (**SOAK PASS**, exit 0) when no cg-pcre2 series grows or
slows. libpcre2's rows are printed beside them to compare against. The 1
MiB floor keeps a few pages of allocator noise from reading as growth, and
the noise band is the consumer scorecard's, provisional in the same way.

## Results

**2026-11-26, run `20261125-225304-11ffda0`** on c4a-standard-16 (aarch64)
and c4-standard-16 (x86_64), 240 minutes each, from 22:56Z. The tree was
main, with one local change to `churn.c`: a per-pattern hash line for each
checked reuse round, to find a failing pattern. That line is not on main,
and it changes no result.

- **Memory: no growth on either architecture.** No series grows. Every
  cg-pcre2 churn process stays within 0.6% of its first hour after the
  warmup, so each cache it fills stays bounded over 4 hours: the match
  data's caches, the lazy DFA cache, compile churn, the lazily decoded
  serialized code and the bytewise-copy cache.
- **Throughput: no slowdown on aarch64.** On x86_64, cg-pcre2's `copy`
  (-5.7%) and `threads` (-6.3%) read *slows*. libpcre2 slowed over the
  same hours in five of its seven series, by up to 7.6% (`serial`), and
  cg-pcre2's `threads` dipped and came back. Its 30-minute means after the
  warmup were 3,341, 3,081, 3,001, 2,885, 3,052 and 3,107 rounds a minute.
  This reads as the machine's drift, not as a trend, but the 2% band
  (provisional) calls it a slowdown, so the x86_64 verdict is **SOAK
  FAIL** until a rerun or the variance study settles it.
- **Answers:** nginx's answers and every churn mode's hashes agree on both
  architectures. The run first reported a MISMATCH in `reuse` at round
  18400. That was the comparison's own fault: the two hashes are the same
  string (`12e8069047359598`), and busybox awk read them as numbers. The
  comparison now treats them as strings.

aarch64:

| series | library | RSS first, MiB | RSS last, MiB | change | slope, KiB/h | memory | throughput first | throughput last | change | throughput |
|---|---|---:|---:|---:|---:|---|---:|---:|---:|---|
| compile | pcre2 | 2.4 | 2.4 | +0.0% | 0 | no growth | 2732576 | 2406470 | -11.9% | slows |
| compile | cg-pcre2 | 6.5 | 6.5 | +0.0% | 0 | no growth | 1060236 | 1060910 | +0.1% | no slowdown |
| copy | pcre2 | 2.4 | 2.4 | +0.0% | 0 | no growth | 8310911 | 9197739 | +10.7% | no slowdown |
| copy | cg-pcre2 | 8.6 | 8.6 | +0.0% | 0 | no growth | 2026465 | 2040922 | +0.7% | no slowdown |
| dfa | pcre2 | 2.5 | 2.5 | +0.0% | 0 | no growth | 10215 | 11534 | +12.9% | no slowdown |
| dfa | cg-pcre2 | 11.8 | 11.8 | +0.0% | 0 | no growth | 49374 | 49420 | +0.1% | no slowdown |
| nginx | pcre2 | 29.3 | 29.3 | +0.0% | 0 | no growth | 251174 | 252584 | +0.6% | no slowdown |
| nginx | cg-pcre2 | 43.6 | 43.6 | +0.0% | 0 | no growth | 251492 | 253538 | +0.8% | no slowdown |
| reuse | pcre2 | 2.4 | 2.4 | +0.0% | 0 | no growth | 2290 | 2660 | +16.1% | no slowdown |
| reuse | cg-pcre2 | 35.3 | 35.3 | +0.0% | 0 | no growth | 7928 | 7772 | -2.0% | no slowdown |
| serial | pcre2 | 2.4 | 2.4 | +0.0% | 0 | no growth | 2979170 | 2834152 | -4.9% | slows |
| serial | cg-pcre2 | 7.4 | 7.4 | +0.0% | 0 | no growth | 107480 | 107261 | -0.2% | no slowdown |
| threads | pcre2 | 6.7 | 6.7 | +0.0% | 0 | no growth | 3216 | 2472 | -23.1% | slows |
| threads | cg-pcre2 | 38.9 | 38.9 | +0.0% | 0 | no growth | 4206 | 4304 | +2.3% | no slowdown |

x86_64:

| series | library | RSS first, MiB | RSS last, MiB | change | slope, KiB/h | memory | throughput first | throughput last | change | throughput |
|---|---|---:|---:|---:|---:|---|---:|---:|---:|---|
| compile | pcre2 | 3.0 | 3.0 | +0.0% | 0 | no growth | 2079282 | 2006538 | -3.5% | slows |
| compile | cg-pcre2 | 6.2 | 6.2 | +0.0% | 0 | no growth | 915265 | 932606 | +1.9% | no slowdown |
| copy | pcre2 | 3.0 | 3.0 | +0.0% | 0 | no growth | 8424978 | 7878156 | -6.5% | slows |
| copy | cg-pcre2 | 7.8 | 7.8 | +0.1% | 6 | no growth | 1878822 | 1771664 | -5.7% | slows |
| dfa | pcre2 | 3.1 | 3.1 | +0.0% | 0 | no growth | 11371 | 11476 | +0.9% | no slowdown |
| dfa | cg-pcre2 | 11.9 | 11.9 | +0.0% | 0 | no growth | 41943 | 41746 | -0.5% | no slowdown |
| nginx | pcre2 | 26.4 | 26.4 | +0.0% | 3 | no growth | 324452 | 320369 | -1.3% | no slowdown |
| nginx | cg-pcre2 | 41.0 | 41.0 | +0.0% | 0 | no growth | 324385 | 321797 | -0.8% | no slowdown |
| reuse | pcre2 | 3.0 | 3.0 | +0.0% | 0 | no growth | 2030 | 1969 | -3.0% | slows |
| reuse | cg-pcre2 | 35.5 | 35.7 | +0.6% | 111 | no growth | 6221 | 6129 | -1.5% | no slowdown |
| serial | pcre2 | 3.0 | 3.0 | +0.0% | 0 | no growth | 2383719 | 2203148 | -7.6% | slows |
| serial | cg-pcre2 | 6.4 | 6.4 | +0.1% | 4 | no growth | 82980 | 81848 | -1.4% | no slowdown |
| threads | pcre2 | 3.2 | 3.2 | +0.0% | 0 | no growth | 2263 | 2262 | -0.1% | no slowdown |
| threads | cg-pcre2 | 38.3 | 38.4 | +0.1% | 50 | no growth | 3304 | 3096 | -6.3% | slows |
