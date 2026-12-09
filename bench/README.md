# Benchmarks

cg-pcre2's performance is measured against Wolfi's libpcre2-8, both its
interpreter and its JIT, through the same C ABI (design 9). One program,
`cg-pcre2-bench.c`, is built against Wolfi's `pcre2-dev` like the consumers.
It runs on libpcre2-8, and with `LD_LIBRARY_PATH` set it runs on cg-pcre2's
`libpcre2-8.so.0`. Each comparison is therefore the same binary making the
same calls. `ci/bench.sh` builds both and runs the program four times:

| run | library | calls |
|---|---|---|
| `pcre2` | Wolfi libpcre2-8 | `pcre2_match` |
| `pcre2-jit` | Wolfi libpcre2-8 | `pcre2_jit_compile`, then `pcre2_jit_match` |
| `cg-pcre2` | cg-pcre2 | `pcre2_match` |
| `cg-pcre2-jit` | cg-pcre2 | the same calls as `pcre2-jit`; they run the same matcher (design 4.7) |

It prints a table with each run's value, cg-pcre2's speed-up over `pcre2` and
over `pcre2-jit` (`vs pcre2` and `vs jit`, from the `cg-pcre2` run; above 1
means cg-pcre2 is faster), and the match count. It also prints the source,
the date, the machine, `nproc` and both library versions. The same output
and the raw TSV go to `target/remote-out/bench/cg-pcre2-bench-<arch>.txt` and
`.tsv`.

## Running it

```sh
make bench-vm PROJECT=<gcp-project> NAME=consumers     # reportable: a c4a and a c4 spot VM
make bench-vm PROJECT=<gcp-project> NAME=consumers ARGS="--only php,nginx --reps 9"
make bench-vm PROJECT=<gcp-project> NAME=none ARGS="--only 'short-calls*' --reps 9"   # the program above, reportable
make bench ARGS='--size 1M --reps 1'   # quick check: numbers not reportable
make bench ARGS=--selftest             # the harness's self-test
```

`make bench` leaves its results in the worktree's `target/remote-out/bench/`.
`make bench-vm` runs from this machine and leaves its results in
`target/vm-out/<run>/` (below). `ARGS` go to the program:

| argument | default | effect |
|---|---|---|
| `--size N[K\|M\|G]` | `16M` | size of the generated texts |
| `--reps N` | `5` | timed runs per workload; the median is reported (after one untimed warm-up run) |
| `--only GLOB[,GLOB...]` | all | workloads to run (shell globs, for example `'cata-*'`) |

`target/bench/cg-pcre2-bench --list` prints the workloads. `NAME=<suite>`
runs `bench/<suite>/run.sh` instead (see "Suites" below).

**Reportable numbers come from `make bench-vm`** (`ci/bench-vm.sh`): one
GCE spot VM per architecture, `c4a-standard-16` (Google Axion, aarch64)
and `c4-standard-16` (Intel Emerald Rapids, x86_64), created for the run
and deleted after it, on an interrupt too (GCE's maximum run time,
`--max-run`, covers a `kill -9`). It needs `gcloud` authenticated for a
GCP project of your own, passed as `PROJECT` (or `BENCH_VM_PROJECT`); the
repository names none. Each VM gets the tree as it is on disk, runs
`ci/bench.sh NAME ARGS` in a Wolfi container with the packages of the
development environment (but the proof tools and `claude`), and sends back
`target/remote-out/bench` with `vm.txt`, the machine type, CPU and kernel
it ran on. A VM has no service account, and GCE deletes it after
`--max-run` (2 hours) whatever happens; a preempted VM is retried once.
For the consumers suite it ends with the consumer benchmark scorecard over
both architectures (`bench/consumers/README.md`, "Consumer benchmark
scorecard").

Shared cloud machines whose CPU is not pinned are not reportable: five
16 vCPU amd64 machines opened at once on 2026-11-18 landed on two CPU
generations (four Xeon 8375C, one Xeon 6975P-C), a fixed CPU loop's
median varied by 41% between them, and back-to-back runs on one machine
by 13% to 40%. (The arm64 machines were steady, 2% to 4%, but on
Neoverse-V1, not the V2 of c4a.) Their size sets only the
architecture, CPUs, memory and disk. The following are not reportable:

- `make bench` on any machine but the bench VMs;
- numbers from a laptop or another machine outside `make bench-vm`;
- the on-request `bench` check (label `ci/run:bench`), which runs the head
  once on a shared medium runner with no main arm to compare against.

They are fine for checking that the harness runs and the counts agree,
and for a first look at the ratios against `bench/baseline.md`.

Run the before and after of a comparison as two `make bench-vm` runs back
to back, or check out both and run them in one VM by hand; compare only
runs whose `vm.txt` names the same machine type and CPU.

## Results must agree

Each workload prints one TSV line per run:

```
library  mode  workload  value  unit  count
cg-pcre2    interp  email   21248.3  MB/s  402
```

The count is the number of matches, or of patterns compiled. It must be
the same in all four runs. Otherwise the table is followed by a `MISMATCH`
line and the run exits 1, so a perf change cannot silently change
results. The catastrophic workloads are the exception. Their count is the
return code (`rc=-47` is `PCRE2_ERROR_MATCHLIMIT`), which may legitimately
differ, since cg-pcre2 can finish where libpcre2 gives up. If the codes
differ, the run prints a `differs (allowed)` line with each run's code.
The program also checks that every timed run gives the warm-up's count,
and that each run loaded the library it was meant to (`--expect`).

## Workloads

The texts are generated with a fixed seed, so they are identical on every
run and machine for a given `--size`. MB is 2^20 bytes. The English-like
text is lines of common words, with known rates of the items the patterns
look for: "Sherlock Holmes", "Watson", e-mail addresses, dates, repeated
words, `foo`/`bar`/`baz` words before a full stop, numbers, lines starting
with "the" and ending with "of". The UTF-8 text mixes Cyrillic, Greek,
accented Latin, CJK and ASCII words.

| workload | measures |
|---|---|
| `sherlock` ... `holmes-watson-backref-i` | throughput (MB/s) of finding every match in the text, each search starting where the last match ended: literals, caseless alternations, classes, multiline anchors, backreferences, lookaround |
| `utf8-watson` | a UTF-mode pattern (`\p{Lu}\p{Ll}+ Ватсон`) on the UTF-8 text, never with `PCRE2_NO_UTF_CHECK`. In the interp runs every call validates the rest of the subject, as `pcre2_match` does without that option. The jit runs call `pcre2_jit_match`, which skips that check in both libraries, so they run as `utf8-watson-nocheck`'s do. |
| `utf8-watson-nocheck` | the same, with `PCRE2_NO_UTF_CHECK` on every call after the first |
| `utf8-jit-walk` | pairs of words (`(\S+) (\S+)`, UTF mode) on the UTF-8 text, each search starting where the last match ended: the jit runs call `pcre2_jit_match` without `PCRE2_NO_UTF_CHECK`, as GLib does. The interp runs, and a jit run whose `pcre2_jit_compile` failed (which calls `pcre2_match`), pass it after the first call. A `pcre2_jit_match` that checked the rest of the subject per call would make this quadratic. |
| `utf8-dot`, `utf8-dot-nocheck` | a UTF-mode pattern with a counted `.` (`\p{Lu}.{1,10} Ватсон`), without and with `PCRE2_NO_UTF_CHECK` after the first call. As in `utf8-watson`, only the interp runs of `utf8-dot` check the subject. |
| `utf8-dot-lines-nocheck` | whole lines matching `(?m)^\p{Lu}.*\p{Ll}$`, with `PCRE2_NO_UTF_CHECK` after the first call |
| `utf8-invalid-watson`, `utf8-invalid-dot` | `utf8-watson`'s and `utf8-dot`'s patterns with `PCRE2_MATCH_INVALID_UTF`, on the UTF-8 text with an invalid sequence at about one byte in 2K (a stray continuation byte, a byte never in UTF-8, a truncated character, an overlong encoding or a surrogate; fixed seed) |
| `callout-ing`, `callout-auto-email` | throughput (MB/s) with a `pcre2_set_callout` callback that returns 0: numbered callouts before and inside a match (`\b(?C1)[a-z]+(?C2)ing\b`), and `PCRE2_AUTO_CALLOUT` (`\w+@\w+\.com`). The count is the matches only: where a callout runs, and how often, may differ between the interpreter and the JIT, so the callouts per run and the sum of their numbers go to stderr and are not compared. |
| `email-groups-ovec1` | a pattern with groups matched into `pcre2_match_data_create(1, NULL)`: only group 0 is wanted (design 9, item 3) |
| `prefilter-*` | VM patterns that have required literals, for the prefilter work |
| `group-*` | VM patterns with an atomic group or a lookaround of more than one step, the programs BT-group gives native code |
| `verb-*` | VM patterns with `(*COMMIT)`, `(*SKIP)` or `(*THEN)`, the programs BT-verbs gives native code |
| `refi-*` | VM patterns with a caseless backreference, the programs BT-ref-i gives native code |
| `refiu-*` | the same in UTF mode, the programs BT-ref-iU gives native code with a bail to the VM at a group's unit at or above 0x80 or at `K`, `k`, `S` or `s` against a subject's unit at or above it (any other ASCII unit against one is a mismatch), on ASCII and on UTF-8 text |
| `refu-utf8-word-repeat` | the case-sensitive control of `refiu-utf8-word-repeat`: `(\w+) \1` in UTF mode on UTF-8 text |
| `memo-ing-word` | `\b(?:(?>\w)\|\w\w)*ing\b` on English text: a loop with memo points, the programs BT-memo gives native code with memo credit |
| `callout-ing-word` | `\b\w+(?C1)ing\b` on English text with no callout function set, the programs the callout family gives native code. `callout-ing` and `callout-auto-email` set a callback; this row does not. |
| `napl-*` | non-atomic lookaheads on English text: `\b(*napla:\w+ing\b)\w+`, and `\b(*napla:(\w+)ing\b)(*PRUNE)\1`, a verb beside one |
| `replit-utf8-on` | `( )\x{43e}*\x{43d}+\1` in UTF mode on UTF-8 text: repeated wide literals. Every wide item is a repeat: with a lone wide literal after the repeat, every run bailed to the VM. |
| `sr-ing-word` | `\b(*sr:\w+)ing\b` on English text: a script run outside UTF mode |
| `lbu-*` | UTF lookbehinds in UTF mode on UTF-8 text: zero-length (`(?<!^)\bthe\b`), one step over a wide literal (`\bof(?<!\x{43e}f)\b`), and a group of one length (`\b(?:the\|and)\b(?<=(\w)\w\w)`). Each starts with ASCII text, so its attempts start on ASCII units: a UTF program whose runs mostly bail at a wide unit turns its native code off. |
| `vlb-after-short-word` | `(?<=\b(?:the\|of\|and) )\w+` on English text: a variable-length lookbehind outside UTF mode |
| `xg-*` | `\X` on English text (`xg-one-unit`) and in UTF mode on UTF-8 text (`xg-utf8-one-unit`): every match one character, so each call's entry and exit dominate, not a template (BT-X) |
| `short-calls` | per-call overhead (ns per call): 1M calls of `^(\d+)-(\d+)$` on a 14-byte subject |
| `short-calls-2-patterns`, `short-calls-2-match-data` | 1M calls alternating `(?i)^[a-z_][a-z0-9_]{2,31}$` and `^(\d{4})-(\d{2})` on `user_4821`, with one match data for both (as PHP and nginx do) or one each |
| `backtrack` | `(\w+\s?)*\d$` on a 27-byte subject with no match, in ms per call: the backtracking cost the JIT is good at |
| `compile-generated` | `pcre2_compile` of 1000 patterns like `(?<y1>\d{4})-(\d\d)-(\d\d)\|foo1[a-z]+bar` (us per pattern). In the jit runs this includes `pcre2_jit_compile`. |
| `compile-testinput1`, `compile-testinput2` | `pcre2_compile` of every pattern in upstream's testinput1 and testinput2 that compiles (us per pattern; the count is how many compiled). The simple compile modifiers are applied. Patterns given in hex, with `expand`, or for the POSIX or convert APIs are skipped. |
| `dfa-*` | `pcre2_dfa_match` over the text (MB/s), for the DFA work. These run only in the interp runs. |
| `subst-*`, `utf8-subst-case` | `pcre2_substitute` with `PCRE2_SUBSTITUTE_GLOBAL` over the text (MB/s): a group in the replacement (`subst-watson-i`), named groups (`subst-date-named`), an extended replacement with case changes (`subst-case`), an empty match at each hit (`subst-empty-lookahead`, `(?=Watson)`: the `PCRE2_NOTEMPTY_ATSTART` retry and the bumpalong after it; a capital `W` starts only `Watson` and `WATSON` in the text, so about seven attempts in nine are hits (each `WATSON` is a failed lookahead) and the time is mostly the global loop's per-hit work), and UTF mode with case changes on non-ASCII letters (`utf8-subst-case`, `\p{Lu}\p{Ll}+` to `\U$0` on the UTF-8 text). The output buffer always has room, so the `PCRE2_SUBSTITUTE_OVERFLOW_LENGTH` path is left out: it is a two-pass call, not throughput. The count is the number of substitutions times 2^32 plus a 32-bit FNV-1a hash of the output, so the libraries must agree on the substituted text as well as on the matches. `subst-callout-watson-i` and `subst-callout-skip-date` are `subst-watson-i` and `subst-date-named` with a `pcre2_set_substitute_callout` callback that accepts each substitution, or skips every third; their count's low 32 bits are also XORed with an FNV-1a hash of what the callback was shown (the substitution's number, the output offsets and the match's offsets). |
| `partial-soft-ing`, `partial-hard-ing`, `partial-hard-email` | every match over the text as if it came in 1000-byte chunks, with `PCRE2_PARTIAL_SOFT` or `PCRE2_PARTIAL_HARD` (MB/s; the jit runs compile with the matching `PCRE2_JIT_PARTIAL_*` mode). Each search runs to the end of the chunks seen so far; after a partial match the next search waits for the next chunk and starts at the partial match's start, as a streaming caller does. The count is the complete matches times 2^32 plus the partial results. |
| `cata-*` | catastrophic backtracking on short subjects, in ms per call, for the memoization work: an alternation or a loop before lookaround, and loops of atomic groups. The return code may differ (see above). |

A PR that gives a new family of patterns native code adds rows for it in
the same PR: patterns that take the new path, on the generated texts (or
a small fixed text the row brings), named after the family, with a line
in the table above. The PR times the family with those rows
(`ci/bench.sh --only 'family-*'`), not with a separate driver, and a
`make bench` run shows that the four runs' counts agree. A family that lands
without rows cannot be measured again or followed on main.

## Code alignment

`.cargo/config.toml` builds every crate with
`-C llvm-args=-align-all-functions=6 -C llvm-args=-align-loops=64`:
every function and every loop header starts on a 64-byte boundary.
Without it, a row could move by up to 15% when nothing it runs had
changed. Adding or removing a few bytes of cg-pcre2 code shifts the code
linked after it, so the hot loops of unchanged code (memchr's
`memmem` searchers on `email` and `sherlock`, cg-pcre2's UTF-8 scans on
`utf8-watson`) land at a different offset within a 64-byte line. That
made a per-row "no worse than main" bar unmeasurable. With the
alignment pinned, a function's code keeps its offsets whatever is
linked before it, and across such builds those rows move by no more
than run-to-run noise.
The cost is about 10% more `.text` on aarch64 and 8% on x86_64, with
the suite's geomean within noise of the unpinned build.

The flags reach every cargo build in the repository, `ci/bench.sh` and
the Wolfi package's `make install` included. `RUSTFLAGS` or `CARGO_ENCODED_RUSTFLAGS` in the
environment replaces them: a build that sets it for a comparison
includes both flags, or its numbers are not comparable with main's.
So does a `target.<triple>.rustflags` entry, from
`CARGO_TARGET_<TRIPLE>_RUSTFLAGS` or a `CARGO_HOME` config: cargo
takes rustflags from one source only. `ci/bench.sh` checks the
`rustc` command cargo ran for cg-pcre2-capi, whose fat-LTO invocation
generates every crate's code, and stops if either flag is missing.

## Reporting numbers in a PR

A PR labelled `kind/perf` includes before/after numbers from
`make bench-vm` (CONTRIBUTING.md "Benchmarks"; `NAME=none
ARGS="--only ..."` for this program's rows). A PR that changes the compile
pipeline or the matchers shows that nothing regressed by more than noise.
The report contains:

- the machine of each run, from its `vm.txt` (`c4a-standard-16`,
  `c4-standard-16` or both; both if the change is architecture-specific),
  with the before and after runs on the same machine type and CPU, one
  right after the other;
- the commit ids of the two runs (main and the PR's head), and the
  `source:` line of each run;
- the comparison, named: before vs after for cg-pcre2, plus where cg-pcre2 now
  stands against `pcre2` (interpreter) or `pcre2-jit`. "Faster" always
  says faster than what (design 9).
- a table of the affected workloads (and any that moved by more than
  noise):

```
machine: c4a-standard-16 (Neoverse-V2, spot), ARGS: --reps 9
before: main 1234abc   after: issue-187 5678def

| workload | before | after | change | pcre2 | pcre2-jit |
|---|---|---|---|---|---|
| prefilter-lookbehind-alt (MB/s) | 1597 | 9800 | 6.1x | 2221 | 11890 |
```

Whole-program timings move between runs even on a bench VM. Treat a
difference of a few percent as noise until a re-run with more `--reps`
repeats it.

Numbers from `make bench`, or from a driver that is not checked
in, may sit beside the table, labelled as such, but they do not decide
whether a change lands: back-to-back runs on one shared machine move by
13% to 40% ("Running it"). The project's thresholds for a measured cost (about 2%
on a hot path, about 10% on a real workload) are judged on a `make
bench-vm` pair with `--reps 9`. 2% is also the scorecard's noise band,
which is provisional until a study of the bench VMs' run-to-run noise sets
it, so re-run a cost near it before it counts. Time what the change
touched with this program's rows or a suite's workloads, so that the same
numbers can be measured again later.

## Suites

`NAME=<suite>` (`make bench NAME=<suite>`) runs
`bench/<suite>/run.sh ARGS` after building cg-pcre2's library and the
program and printing the environment. Its environment has `CG_PCRE2_LIB` (a
directory holding only cg-pcre2's `libpcre2-8.so*`), `CG_PCRE2_ROOT`,
`CG_PCRE2_BENCH` (the built `cg-pcre2-bench`) and `CG_PCRE2_BENCH_OUT` (its
directory under `target/remote-out/bench/`). An unknown suite fails with a
message listing the suites there are. The suites have their own READMEs:

- `rebar/`: the rebar benchmark sets with a `cg-pcre2` engine
  ([bench/rebar/README.md](rebar/README.md));
- `consumers/`: consumer workloads such as `grep -P`, nginx and PHP
  ([bench/consumers/README.md](consumers/README.md));
- `registry/`: the per-call cost of finding a code object's pattern, in
  PHP's and HAProxy's call patterns ([bench/registry/README.md](registry/README.md)).
- `soak/`: a 4-hour run of nginx and of each cache's calls on both
  libraries at once, for growth and slowdown over time
  ([bench/soak/README.md](soak/README.md)).

The first baseline is in [baseline.md](baseline.md).
