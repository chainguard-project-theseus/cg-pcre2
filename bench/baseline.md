# Baseline

Measured before the project was renamed cg-pcre2; the
names below are the current ones.

The first `make bench` numbers, from the default run on each GCE builder
(16 MB texts, 5 timed runs per workload, the median reported). Both runs
measure main `cdeb310` plus the harness, so the engine is the MVP's. Each
section's `source:` line is the git tree id of the files measured:

- **amd64:** tree `4e0d934`. No other container used the CPU.
- **arm64:** tree `0425cee`, which differs from `4e0d934` only by this
  file's amd64 section. Other workers' containers were using about 2.7 of
  the 32 cores. The numbers agree with an earlier run on an idle builder
  to within about 2%.

`vs pcre2` and `vs jit` are cg-pcre2's speed-up (its `pcre2_match` run) over
libpcre2's interpreter and over its JIT. Above 1 means cg-pcre2 is faster;
`bench/README.md` explains the workloads and the columns. A rerun on each
builder agreed with these numbers to within a few percent.

Where cg-pcre2 stands at this baseline:

- It beats the libpcre2 interpreter, and often the JIT, on the patterns the
  linear-time engine runs (literals, classes, alternations): `email` and
  `email-groups-ovec1` by two orders of magnitude, `utf8-watson-nocheck`,
  `long-word` and `ing-word` by about 10x.
- It is slower than both on the VM workloads (backreferences, lookaround:
  `repeated-word`, `lookbehind-holmes`, `lookahead-example`, `prefilter-*`),
  on per-call overhead, on compile time (8 to 20 times the interpreter's), on
  the DFA and on the catastrophic workloads. These are the targets of the
  performance work.
- `utf8-watson` is slower than `-nocheck` because every call checks the
  rest of the subject, as libpcre2's `pcre2_match` does too. libpcre2's
  `pcre2_jit_match` skips that check.

## amd64 (c4-standard-32), x86_64

```
source:    tree 4e0d9344273aeef73c9b9f60ce36dcd87a3eb023 (no usable .git: compare with git rev-parse HEAD^{tree})
date:      2026-10-23T15:39:19Z
machine:   x86_64, INTEL(R) XEON(R) PLATINUM 8581C CPU @ 2.30GHz, nproc 32
kernel:    6.12.111+deb13-cloud-amd64
libpcre2:  10.49 2026-09-28 jit=1 (libpcre2-8-0-10.49-r1)
cg-pcre2:  10.49 2026-09-28 (cg-pcre2 0.1.0) jit=1
cc:        cc (Wolfi 16.2.0-r1) 16.2.0
rustc:     rustc 1.98.1 (48a229cea 2026-09-01)
args:      (defaults)
workload                   unit       pcre2  pcre2-jit   cg-pcre2   cg-pcre2-jit vs pcre2   vs jit  count
sherlock                   MB/s       10034      17014      12400        11818    1.24x    0.73x  17225
sherlock-watson-i          MB/s       283.2       1108       2125         2147    7.50x    1.92x  36868
email                      MB/s        53.8      385.7      15521        14485     289x   40.24x  3399
holmes-line-m              MB/s       100.8       1392      584.4        583.6    5.79x    0.42x  18603
repeated-word              MB/s        46.2      175.1       28.2         27.5    0.61x    0.16x  25286
lookbehind-holmes          MB/s        8981      16612       2766         2702    0.31x    0.17x  16649
lookahead-example          MB/s        36.4      273.5       17.3         16.7    0.48x    0.06x  3365
date                       MB/s        2054      22522      15685        14852    7.64x    0.70x  6782
long-word                  MB/s        60.2      228.2      589.5        589.0    9.79x    2.58x  32526
the-of-line-m              MB/s       370.1       1035       1176         1176    3.18x    1.14x  5796
ing-word                   MB/s        31.5      427.0      471.9        469.9   14.97x    1.11x  107189
holmes-watson-backref-i    MB/s       181.9      983.4      135.8        134.6    0.75x    0.14x  3785
utf8-watson                MB/s        23.6      269.4       41.3         41.3    1.75x    0.15x  26
utf8-watson-nocheck        MB/s        55.3      269.1      549.0        548.8    9.94x    2.04x  26
email-groups-ovec1         MB/s        37.5      380.1       8939         8641     238x   23.52x  6691
prefilter-lookbehind-alt   MB/s        1724      10372       1613         1579    0.94x    0.16x  28103
prefilter-foo-lookahead    MB/s       599.5       5753      477.1        463.3    0.80x    0.08x  6525
short-calls                ns          69.6       17.4       88.7         90.5    0.79x    0.20x  1000000
backtrack                  ms          38.8      5.410   7.50e-05     6.60e-05  517057x   72139x  0
compile-generated          us         1.029      6.215       24.9         24.8    0.04x    0.25x  1000
compile-testinput1         us         1.095      5.795      9.105        9.084    0.12x    0.64x  1378
compile-testinput2         us         1.203      7.779      9.250        9.169    0.13x    0.84x  1820
dfa-date                   MB/s        1624          -      323.1            -    0.20x        -  6782
dfa-sherlock-watson-i      MB/s       256.8          -       34.8            -    0.14x        -  36868
cata-alt-lookahead         ms         102.3       25.3      168.6        169.6    0.61x    0.15x  rc=-47
cata-lookbehind            ms         100.9       15.3      305.5        305.1    0.33x    0.05x  rc=-47
cata-atomic-possessive     ms          30.4      0.583       80.8         81.9    0.38x    0.01x  rc=-1
cata-atomic                ms          38.1      2.455       95.3         94.4    0.40x    0.03x  rc=-1
cata-atomic-nested         ms         110.4       10.1      161.4        158.9    0.68x    0.06x  rc=-47
vs pcre2, vs jit: cg-pcre2 (pcre2_match) over pcre2 and pcre2-jit, >1 is faster
```

## arm64 (c4a-standard-32, Axion), aarch64

```
source:    tree 0425cee1eec4eefd65ac88e723895b0d68b1e713 (no usable .git: compare with git rev-parse HEAD^{tree})
date:      2026-10-23T16:33:55Z
machine:   aarch64, Arm Neoverse-V2 (CPU implementer 0x41, part 0xd4f), nproc 32
kernel:    6.12.111+deb13-cloud-arm64
libpcre2:  10.49 2026-09-28 jit=1 (libpcre2-8-0-10.49-r1)
cg-pcre2:  10.49 2026-09-28 (cg-pcre2 0.1.0) jit=1
cc:        cc (Wolfi 16.2.0-r1) 16.2.0
rustc:     rustc 1.98.1 (48a229cea 2026-09-01)
args:      (defaults)
workload                   unit       pcre2  pcre2-jit   cg-pcre2   cg-pcre2-jit vs pcre2   vs jit  count
sherlock                   MB/s        8154      14585      10269        10138    1.26x    0.70x  17225
sherlock-watson-i          MB/s       262.4       1005       1780         1784    6.78x    1.77x  36868
email                      MB/s        47.2      409.2      12070        11764     256x   29.50x  3399
holmes-line-m              MB/s       111.1       1185      467.3        467.1    4.21x    0.39x  18603
repeated-word              MB/s        42.3      191.0       15.2         15.3    0.36x    0.08x  25286
lookbehind-holmes          MB/s        7096      14810       1917         1927    0.27x    0.13x  16649
lookahead-example          MB/s        33.6      286.3       10.4         10.4    0.31x    0.04x  3365
date                       MB/s        1643      23635      13950        14033    8.49x    0.59x  6782
long-word                  MB/s        53.5      239.0      468.8        468.3    8.77x    1.96x  32526
the-of-line-m              MB/s       356.0      974.1      913.0        917.2    2.56x    0.94x  5796
ing-word                   MB/s        30.9      428.3      374.9        373.7   12.14x    0.88x  107189
holmes-watson-backref-i    MB/s       171.2      926.2       78.4         78.7    0.46x    0.08x  3785
utf8-watson                MB/s        26.6      237.3       48.5         48.5    1.82x    0.20x  26
utf8-watson-nocheck        MB/s        58.2      237.3      638.3        637.6   10.97x    2.69x  26
email-groups-ovec1         MB/s        32.4      389.6       7516         7534     232x   19.29x  6691
prefilter-lookbehind-alt   MB/s        1401       8515      922.3        928.8    0.66x    0.11x  28103
prefilter-foo-lookahead    MB/s       575.4       5108      285.2        285.6    0.50x    0.06x  6525
short-calls                ns          90.3       20.1      120.1        121.8    0.75x    0.17x  1000000
backtrack                  ms          42.8      5.473   1.03e-04     1.08e-04  415406x   53135x  0
compile-generated          us         1.385      5.768       26.0         26.6    0.05x    0.22x  1000
compile-testinput1         us         1.134      4.826      9.811        9.873    0.12x    0.49x  1378
compile-testinput2         us         1.311      7.357      9.857        9.972    0.13x    0.75x  1820
dfa-date                   MB/s        1351          -      252.1            -    0.19x        -  6782
dfa-sherlock-watson-i      MB/s       247.8          -       28.3            -    0.11x        -  36868
cata-alt-lookahead         ms          95.9       26.8      341.1        345.6    0.28x    0.08x  rc=-47
cata-lookbehind            ms         117.0       15.0      581.9        583.2    0.20x    0.03x  rc=-47
cata-atomic-possessive     ms          25.6      1.025      211.6        214.3    0.12x    0.00x  rc=-1
cata-atomic                ms          42.0      6.077      236.9        241.3    0.18x    0.03x  rc=-1
cata-atomic-nested         ms         114.4       11.1      326.2        333.8    0.35x    0.03x  rc=-47
vs pcre2, vs jit: cg-pcre2 (pcre2_match) over pcre2 and pcre2-jit, >1 is faster
```

## Compile time, 2026-12-08

The compile workloads again, on main `adabcfe`'s engine, from `make
bench-vm NAME=none ARGS="--only 'compile-*' --reps 9"` (run
`20261208-214122-baceeec`: c4-standard-16 and c4a-standard-16 spot VMs,
neither preempted). Microseconds per pattern; `vs jit` is cg-pcre2's
speed over libpcre2's compile plus `pcre2_jit_compile`, above 1 is
faster. `Oct` is cg-pcre2's time in the tables above.

| workload | arch | pcre2 | pcre2-jit | cg-pcre2 | cg-pcre2-jit | Oct | vs pcre2 | vs jit |
|---|---|---|---|---|---|---|---|---|
| compile-generated | x86_64 | 1.489 | 8.738 | 9.274 | 9.384 | 24.9 | 0.16x | 0.94x |
| compile-testinput1 | x86_64 | 1.560 | 8.356 | 8.105 | 8.203 | 9.105 | 0.19x | 1.03x |
| compile-testinput2 | x86_64 | 1.724 | 11.1 | 7.727 | 7.821 | 9.250 | 0.22x | 1.44x |
| compile-generated | aarch64 | 1.403 | 5.774 | 8.381 | 8.416 | 26.0 | 0.17x | 0.69x |
| compile-testinput1 | aarch64 | 1.149 | 4.762 | 6.053 | 6.149 | 9.811 | 0.19x | 0.79x |
| compile-testinput2 | aarch64 | 1.340 | 7.166 | 5.721 | 5.817 | 9.857 | 0.23x | 1.25x |

These workloads compile 1,000 to 1,820 mostly distinct patterns in turn,
more than the compile cache's 64 per width, so nearly every compile
misses it: they measure compiling.

rebar's compile benchmarks (`make bench-vm NAME=rebar ARGS="-f compile"`,
run `20261208-214126-0616229`) compile one pattern again and again. On
cg-pcre2 the compile cache answers every compile after the second, so they
measure a repeat compile, not compiling. Geometric mean of speed ratios
(1.00 is the fastest):

| engine | x86_64 | aarch64 | benchmarks |
|---|---|---|---|
| cg-pcre2 | 1.00 | 1.00 | 15 |
| cg-pcre2/jit | 1.10 | 1.08 | 23 |
| pcre2 | 7.33 | 7.53 | 15 |
| pcre2/jit | 31.41 | 22.79 | 23 |
| rust/regex | 50.07 | 49.70 | 33 |

A program that compiles the same pattern repeatedly (GLib's
`g_regex_split_simple`, PHP past its own pattern cache) sees the rebar
figures; one that compiles each pattern once sees the table above.

### x86_64

```
source:    tree 064204477fccf8610a2007fa55967754e9d768fb (no usable .git: compare with git rev-parse HEAD^{tree})
date:      2026-12-08T21:45:09Z
machine:   x86_64, INTEL(R) XEON(R) PLATINUM 8581C CPU @ 2.30GHz, nproc 16
kernel:    7.0.0-1021-gcp
libpcre2:  10.49 2026-09-28 jit=1 (libpcre2-8-0-10.49-r4)
cg-pcre2:     10.49 2026-09-28 (cg) jit=1
cc:        cc (Wolfi 16.2.0-r5) 16.2.0
rustc:     rustc 1.99.1 (58cf8f9c3 2026-10-13)
args:      --only compile-* --reps 9
workload                   unit       pcre2  pcre2-jit   cg-pcre2 cg-pcre2-jit vs pcre2   vs jit  count
compile-generated          us         1.489      8.738      9.274      9.384    0.16x    0.94x  1000
compile-testinput1         us         1.560      8.356      8.105      8.203    0.19x    1.03x  1378
compile-testinput2         us         1.724       11.1      7.727      7.821    0.22x    1.44x  1820
vs pcre2, vs jit: cg-pcre2 (pcre2_match) over pcre2 and pcre2-jit, >1 is faster
```

### aarch64

```
source:    tree 064204477fccf8610a2007fa55967754e9d768fb (no usable .git: compare with git rev-parse HEAD^{tree})
date:      2026-12-08T21:45:21Z
machine:   aarch64, Arm Neoverse-V2 (CPU implementer 0x41, part 0xd4f), nproc 16
kernel:    7.0.0-1021-gcp
libpcre2:  10.49 2026-09-28 jit=1 (libpcre2-8-0-10.49-r4)
cg-pcre2:     10.49 2026-09-28 (cg) jit=1
cc:        cc (Wolfi 16.2.0-r5) 16.2.0
rustc:     rustc 1.99.1 (58cf8f9c3 2026-10-13)
args:      --only compile-* --reps 9
workload                   unit       pcre2  pcre2-jit   cg-pcre2 cg-pcre2-jit vs pcre2   vs jit  count
compile-generated          us         1.403      5.774      8.381      8.416    0.17x    0.69x  1000
compile-testinput1         us         1.149      4.762      6.053      6.149    0.19x    0.79x  1378
compile-testinput2         us         1.340      7.166      5.721      5.817    0.23x    1.25x  1820
vs pcre2, vs jit: cg-pcre2 (pcre2_match) over pcre2 and pcre2-jit, >1 is faster
```
