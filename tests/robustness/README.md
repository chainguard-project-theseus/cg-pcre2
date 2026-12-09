# Robustness tests

The evidence for two release gates, failure behaviour (gate 11) and
threads, fork and loading (gate 12): cg-pcre2 fails the way libpcre2
fails, and it is safe in a real process.

`sh tests/robustness/run.sh` builds the libraries, compiles each test once
and runs it twice: against cg-pcre2 and against Wolfi's libpcre2 (the
`pcre2` package, in `/usr/lib`). Each run must pass on its own, and the
two runs' stdout must be identical. What may differ (allocation counts,
whether a library stays mapped) goes to stderr. The script's header has
the details and the variables. No check runs `run.sh` yet; a planned
change runs `run.sh` from `ci/abi.sh` in the test check.

| Test | Gate | What it shows |
|---|---|---|
| `alloc.c` | 11 | With the n-th allocation of a general context's allocator failing, for every n until the call succeeds, each entry point that allocates returns libpcre2's error, leaves the caller's objects usable and gives every block back. cg-pcre2 allocates only the outer blocks there (ABI-006). |
| `libc-alloc.sh` | 11 | With libc's own n-th allocation failing (an `LD_PRELOAD` allocator, `libc-alloc/fail.c`), for every n until the call succeeds, each scenario's call (`libc-alloc/sweep.c`: compile, match, DFA match, JIT, substitute, match data, serialize, copies, contexts, tables, convert, substrings, pattern info, POSIX) returns libpcre2's error or libpcre2's answer, and never aborts, except at the allocations `libc-alloc.allow` lists, sorted by the failed allocation's call stack. A listed site that no longer aborts fails the test, so the list only shrinks. |
| `limits.c` | 11 | Each limit at its boundary and far past it: nesting, pattern and compiled length, quantifier, lookbehind, name, mark, callout, group and name counts, match, depth and heap limits, offset limit, DFA workspace and output buffers. Deep recursion and long subjects run on the main thread's stack. |
| `threads.c` | 12 | 16 threads on shared codes (JIT-compiled or not) and contexts, and on their own copies, compiles, bytewise copies and decoded codes, give the single-threaded answers. |
| `dlopen.c` | 12 | 500 `dlopen`, use and `dlclose` cycles from new threads, then 500 from the main thread, with no crash and bounded growth. libpcre2 is unloaded and reloaded each time. cg-pcre2 stays mapped while a thread-local destructor it registered is pending (ABI-045): each worker's cycle ends mapped and the next `dlclose` after the worker exits unmaps it, and once the main thread has used it, it stays mapped until the process exits. The test fails unless each count is its library's. |
| `preload.c`, `preload.shim.c` | 12 | The library loads and answers with the allocator and two entry points interposed through `LD_PRELOAD`. |
| `static-tls.sh` | 12 | No library needs static TLS: no `STATIC_TLS` flag and no initial-exec TLS relocations. |

Where cg-pcre2 differs by design, the test prints a line both libraries
agree on and names the `docs/abi-changes.md` entry.
