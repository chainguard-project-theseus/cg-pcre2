/*
 * bench/registry/registry-bench.c: the per-call cost of finding a code
 * object's pattern (bench/registry/README.md), in the shapes of PHP,
 * GNU grep, HAProxy and Varnish.
 * Built against pcre2.h and linked with -lpcre2-8 like cg-pcre2-bench.c, so
 * the same binary runs on libpcre2-8 and, through LD_LIBRARY_PATH, on
 * cg-pcre2.
 *
 * Usage: registry-bench [--lib NAME] [--reps N] [--threads N]
 *          [--calls N] [--only WORKLOAD]
 *
 * php:          PHP 8.4's preg_split: one code object, JIT-compiled, one
 *               match data reused for every call, pcre2_jit_match in a
 *               loop over a 10 KB subject, each call starting where the
 *               last match ended, with `(\s+|[{}()\[\];,=>.$-])`.
 * haproxy-miss: HAProxy 3.x's path_reg ACLs: --threads threads (16) share
 *               50 JIT-compiled anchored patterns like
 *               `^/api/v1/orders/[0-9]+$`; each request tries them in
 *               order until one matches, and each try is
 *               pcre2_match_data_create_from_pattern, pcre2_jit_match and
 *               pcre2_match_data_free (HAProxy's regex_exec2). The path
 *               matches none of them: 50 calls per request.
 * haproxy-hit:  the same, the path of request i matching pattern i % 50:
 *               25.5 calls per request on average.
 * varnish-miss: Varnish 9.x's `req.url ~` regexes: as haproxy-miss, the
 *               patterns not JIT-compiled and each try pcre2_match (VRE
 *               makes a match data per call from the pattern).
 * varnish-hit:  as haproxy-hit, the same way.
 * haproxy-reuse-miss, haproxy-reuse-hit: as haproxy-miss and -hit, each
 *               thread matching with one match data of its own for
 *               every call (pcre2_jit_match), as HAProxy 3.4 keeps one
 *               per thread.
 * crs:          ModSecurity's CRS: 50 JIT-compiled unanchored,
 *               case-insensitive rules, each run on a 1 KB request
 *               text that none matches, a match data made per
 *               pcre2_match call (libmodsecurity's Regex::search).
 * grep:         GNU grep -P: one JIT-compiled pattern, one match data, a
 *               pcre2_jit_match per line of a generated log.
 * php-router:   a PHP router: 60 JIT-compiled patterns tried in order, on
 *               one match data for all of them (PHP's), request i's path
 *               matching pattern i % 60.
 *
 * --threads 1 is the single-threaded path (Apache's prefork, or one
 * worker).
 *
 * Each workload prints one TSV line per run:
 *
 *   library  workload  ns/call  calls  count  insns/call
 *
 * ns/call is the median over --reps timed runs (after one untimed
 * warm-up) of wall time per match call; for the threaded workloads it is
 * wall time times threads over calls (each thread's cost per call).
 * count is the number of matches, which must agree across libraries.
 * insns/call is the instructions retired per call over the timed runs of
 * the single-threaded workloads (php, grep, php-router, and the others
 * with --threads 1), from
 * perf_event_open on Linux or proc_pid_rusage on macOS; 0 where not
 * measured or unavailable. Unlike wall time it does not move with the
 * machine's load.
 */
#if defined(__linux__)
#define _GNU_SOURCE
#else
#define _POSIX_C_SOURCE 200809L
#define _DARWIN_C_SOURCE
#endif
#define PCRE2_CODE_UNIT_WIDTH 8
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <pcre2.h>
#if defined(__linux__)
#include <linux/perf_event.h>
#include <sys/syscall.h>
#include <unistd.h>
#elif defined(__APPLE__)
#include <libproc.h>
#include <sys/resource.h>
#include <unistd.h>
#endif

#define NPATTERNS 50
#define MAXTHREADS 256

static const char *lib = "?";
static int reps = 5;
static int nthreads = 16;
static long calls_arg = 0;

static double now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1e9 + (double)ts.tv_nsec;
}

static void die(const char *what) {
    fprintf(stderr, "registry-bench: %s\n", what);
    exit(2);
}

static pcre2_code *compile(const char *pattern, int jit) {
    int err;
    PCRE2_SIZE off;
    pcre2_code *code = pcre2_compile((PCRE2_SPTR)pattern, PCRE2_ZERO_TERMINATED, 0, &err, &off, NULL);
    if (code == NULL)
        die("compile failed");
    if (jit && pcre2_jit_compile(code, PCRE2_JIT_COMPLETE) != 0)
        die("jit compile failed");
    return code;
}

static int cmp_double(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

/* Instructions retired so far by this process (user space on Linux,
 * perf_event_open; the process's count on macOS, proc_pid_rusage), or 0
 * where neither is available. */
static uint64_t insns(void) {
#if defined(__linux__)
    static int fd = -2;
    if (fd == -2) {
        struct perf_event_attr a;
        memset(&a, 0, sizeof a);
        a.type = PERF_TYPE_HARDWARE;
        a.size = sizeof a;
        a.config = PERF_COUNT_HW_INSTRUCTIONS;
        a.exclude_kernel = 1;
        a.exclude_hv = 1;
        fd = (int)syscall(SYS_perf_event_open, &a, 0, -1, -1, 0);
    }
    uint64_t v = 0;
    if (fd < 0 || read(fd, &v, sizeof v) != (ssize_t)sizeof v)
        return 0;
    return v;
#elif defined(__APPLE__)
    struct rusage_info_v4 ri;
    if (proc_pid_rusage(getpid(), RUSAGE_INFO_V4, (rusage_info_t *)&ri) != 0)
        return 0;
    return ri.ri_instructions;
#else
    return 0;
#endif
}

/* The single-threaded workloads' instructions per call over their timed
 * runs (0: not measured). */
static double insns_per_call;

static void report(const char *workload, double *ns, long calls, long count) {
    qsort(ns, (size_t)reps, sizeof *ns, cmp_double);
    printf("%s\t%s\t%.1f\t%ld\t%ld\t%.0f\n", lib, workload, ns[reps / 2], calls, count, insns_per_call);
    insns_per_call = 0;
    fflush(stdout);
}

/* ------------------------------------------------------------------ php */

static char *php_subject(size_t *len) {
    static const char *line =
        "    $result = array_map(fn($x) => $x->value + 1, $items[$i]); "
        "if ($a >= $b) { return $this->cache[$key] ?? null; }\n";
    size_t n = strlen(line), cap = 10 * 1024;
    char *s = malloc(cap + 1);
    if (s == NULL)
        die("out of memory");
    for (size_t i = 0; i < cap; i++)
        s[i] = line[i % n];
    s[cap] = 0;
    *len = cap;
    return s;
}

/* One preg_split pass: the number of matches. */
static long php_pass(pcre2_code *code, pcre2_match_data *md, const char *s, size_t len) {
    PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
    size_t off = 0;
    long n = 0;
    for (;;) {
        int rc = pcre2_jit_match(code, (PCRE2_SPTR)s, len, off, 0, md, NULL);
        if (rc == PCRE2_ERROR_NOMATCH)
            return n;
        if (rc < 0)
            die("php: match failed");
        n++;
        off = ov[1] > ov[0] ? ov[1] : ov[1] + 1;
        if (off > len)
            return n;
    }
}

static void php(void) {
    size_t len;
    char *s = php_subject(&len);
    pcre2_code *code = compile("(\\s+|[{}()\\[\\];,=>.$-])", 1);
    pcre2_match_data *md = pcre2_match_data_create_from_pattern(code, NULL);
    long per = php_pass(code, md, s, len);
    long passes = calls_arg > 0 ? calls_arg / per + 1 : 1000000 / per + 1;
    double ns[64];
    uint64_t i0 = insns();
    for (int r = 0; r < reps; r++) {
        double t = now();
        for (long p = 0; p < passes; p++)
            if (php_pass(code, md, s, len) != per)
                die("php: count changed");
        /* One call per match plus the final NOMATCH. */
        ns[r] = (now() - t) / (double)(passes * (per + 1));
    }
    if (i0 != 0)
        insns_per_call = (double)(insns() - i0) / (double)(reps * passes * (per + 1));
    report("php", ns, passes * (per + 1), per);
    pcre2_match_data_free(md);
    pcre2_code_free(code);
    free(s);
}

/* ------------------------------------------------- haproxy, varnish */

static const char *words[NPATTERNS] = {
    "orders", "users", "carts", "items", "invoices", "payments", "refunds", "products", "reviews", "ratings",
    "shipments", "returns", "coupons", "vendors", "stores", "regions", "teams", "projects", "tickets", "comments",
    "files", "images", "videos", "albums", "tracks", "playlists", "events", "venues", "bookings", "rooms",
    "flights", "hotels", "cars", "drivers", "routes", "stops", "vehicles", "devices", "sensors", "alerts",
    "metrics", "logs", "traces", "jobs", "tasks", "queues", "topics", "streams", "tables", "indexes",
};

struct shape {
    pcre2_code *codes[NPATTERNS];
    char paths[NPATTERNS][64];
    int hit, jit;
    /* One match data per thread for every call (reuse), or ModSecurity's
     * CRS shape (crs): see the header. */
    int reuse, crs;
    char subject[1100];
    long requests;
    /* A start gate (macOS has no pthread_barrier_t). */
    pthread_mutex_t mu;
    pthread_cond_t cv;
    int waiting, go;
};

struct worker {
    struct shape *h;
    long calls, count;
    pthread_t thread;
};

/* HAProxy's regex_exec2 (pcre2_jit_match), or Varnish's VRE_match
 * (pcre2_match): a match data per call. */
static int exec_fresh(const pcre2_code *code, int jit, const char *subject, size_t len) {
    pcre2_match_data *pm = pcre2_match_data_create_from_pattern(code, NULL);
    int ret = jit ? pcre2_jit_match(code, (PCRE2_SPTR)subject, len, 0, 0, pm, NULL)
                  : pcre2_match(code, (PCRE2_SPTR)subject, len, 0, 0, pm, NULL);
    pcre2_match_data_free(pm);
    return ret >= 0;
}

static void *fresh_worker(void *arg) {
    struct worker *w = arg;
    struct shape *h = w->h;
    static const char miss[] = "/static/img/logo-header-2x.png";
    long calls = 0, count = 0;
    pcre2_match_data *md = h->reuse ? pcre2_match_data_create(32, NULL) : NULL;
    pthread_mutex_lock(&h->mu);
    h->waiting++;
    pthread_cond_broadcast(&h->cv);
    while (!h->go)
        pthread_cond_wait(&h->cv, &h->mu);
    pthread_mutex_unlock(&h->mu);
    for (long i = 0; i < h->requests; i++) {
        if (h->crs) {
            /* Every rule runs on the request text, a match data per call. */
            size_t len = strlen(h->subject);
            for (int k = 0; k < NPATTERNS; k++) {
                calls++;
                count += exec_fresh(h->codes[k], 0, h->subject, len);
            }
            continue;
        }
        const char *path = h->hit ? h->paths[i % NPATTERNS] : miss;
        size_t len = strlen(path);
        for (int k = 0; k < NPATTERNS; k++) {
            calls++;
            int found = md != NULL ? pcre2_jit_match(h->codes[k], (PCRE2_SPTR)path, len, 0, 0, md, NULL) >= 0
                                   : exec_fresh(h->codes[k], h->jit, path, len);
            if (found) {
                count++;
                break;
            }
        }
    }
    if (md != NULL)
        pcre2_match_data_free(md);
    w->calls = calls;
    w->count = count;
    return NULL;
}

static void fresh(const char *name, int jit, int hit, int reuse, int crs) {
    struct shape h;
    struct worker w[MAXTHREADS];
    char pattern[96];
    for (int k = 0; k < NPATTERNS; k++) {
        if (crs)
            snprintf(pattern, sizeof pattern, "(?i)(?:%s|%s_[a-z]+)\\s*[(=]\\s*['\"]?[0-9a-z_]{2,}\\s*(?:--|;|\\|)",
                     words[k], words[(k + 7) % NPATTERNS]);
        else
            snprintf(pattern, sizeof pattern, "^/api/v1/%s/[0-9]+$", words[k]);
        h.codes[k] = compile(pattern, jit);
        snprintf(h.paths[k], sizeof h.paths[k], "/api/v1/%s/%d", words[k], 10000 + 37 * k);
    }
    h.hit = hit;
    h.jit = jit;
    h.reuse = reuse;
    h.crs = crs;
    {
        /* About 1 KB of request line and headers that no rule matches. */
        static const char *part = "GET /catalog/search?q=blue+shoes&page=2&sort=price HTTP/1.1 Host: shop.example "
                                  "User-Agent: Mozilla/5.0 (X11; Linux x86_64) Accept: text/html Cookie: sid=8f3a2c ";
        size_t n = strlen(part), cap = sizeof h.subject - 1;
        for (size_t i = 0; i < cap; i++)
            h.subject[i] = part[i % n];
        h.subject[cap] = 0;
    }
    pthread_mutex_init(&h.mu, NULL);
    pthread_cond_init(&h.cv, NULL);
    long target = calls_arg > 0 ? calls_arg : 200000;
    h.requests = target / (hit && !crs ? NPATTERNS / 2 : NPATTERNS) + 1;
    double ns[64];
    long calls = 0, count = 0;
    uint64_t i0 = 0;
    for (int r = -1; r < reps; r++) {
        h.waiting = h.go = 0;
        if (r == 0)
            i0 = insns();
        for (int t = 0; t < nthreads; t++) {
            w[t].h = &h;
            if (pthread_create(&w[t].thread, NULL, fresh_worker, &w[t]) != 0)
                die("pthread_create");
        }
        pthread_mutex_lock(&h.mu);
        while (h.waiting < nthreads)
            pthread_cond_wait(&h.cv, &h.mu);
        h.go = 1;
        pthread_cond_broadcast(&h.cv);
        double t0 = now();
        pthread_mutex_unlock(&h.mu);
        calls = count = 0;
        for (int t = 0; t < nthreads; t++) {
            pthread_join(w[t].thread, NULL);
            calls += w[t].calls;
            count += w[t].count;
        }
        double elapsed = now() - t0;
        if (r >= 0)
            ns[r] = elapsed * nthreads / (double)calls;
    }
    /* Process-wide counts: per call only with one worker. */
    if (i0 != 0 && nthreads == 1)
        insns_per_call = (double)(insns() - i0) / (double)(reps * calls);
    report(name, ns, calls, count);
    for (int k = 0; k < NPATTERNS; k++)
        pcre2_code_free(h.codes[k]);
}

/* ----------------------------------------------------- grep, php-router */

/* GNU grep -P's shape: one JIT-compiled pattern, one match data, a call
 * per line of a log. */
static void grep(void) {
    enum { LINES = 4096 };
    static char lines[LINES][80];
    static size_t lens[LINES];
    static const char *levels[] = {"info", "debug", "warning", "error", "trace"};
    for (int i = 0; i < LINES; i++)
        lens[i] = (size_t)snprintf(lines[i], sizeof lines[i], "2026-10-27T09:%02d:%02d host%d app[%d]: %s: request %d done",
                                   i % 60, (i * 7) % 60, i % 13, 1000 + i % 97, levels[i % 5], i * 31);
    pcre2_code *code = compile("\\b(?:error|warn\\w*):\\s+\\w+\\s+\\d+", 1);
    pcre2_match_data *md = pcre2_match_data_create_from_pattern(code, NULL);
    long passes = (calls_arg > 0 ? calls_arg : 2000000) / LINES + 1;
    double ns[64];
    long count = 0;
    uint64_t i0 = 0;
    for (int r = -1; r < reps; r++) {
        if (r == 0)
            i0 = insns();
        double t = now();
        count = 0;
        for (long p = 0; p < passes; p++)
            for (int i = 0; i < LINES; i++)
                count += pcre2_jit_match(code, (PCRE2_SPTR)lines[i], lens[i], 0, 0, md, NULL) > 0;
        if (r >= 0)
            ns[r] = (now() - t) / (double)(passes * LINES);
    }
    if (i0 != 0)
        insns_per_call = (double)(insns() - i0) / (double)(reps * passes * LINES);
    report("grep", ns, passes * LINES, count / passes);
    pcre2_match_data_free(md);
    pcre2_code_free(code);
}

/* A PHP router: 60 JIT-compiled patterns tried in order with preg_match,
 * on PHP's one match data for every pattern; request i's path matches
 * pattern i % 60. */
static void php_router(void) {
    enum { ROUTES = 60 };
    static const char *extra[ROUTES - NPATTERNS] = {"a", "b", "c", "d", "e", "f", "g", "h", "i", "j"};
    pcre2_code *codes[ROUTES];
    char paths[ROUTES][64], pattern[96];
    for (int k = 0; k < ROUTES; k++) {
        const char *w = k < NPATTERNS ? words[k] : extra[k - NPATTERNS];
        snprintf(pattern, sizeof pattern, "^/%s/(\\d+)(?:/([a-z]+))?$", w);
        codes[k] = compile(pattern, 1);
        snprintf(paths[k], sizeof paths[k], "/%s/%d/edit", w, 100 + k);
    }
    pcre2_match_data *md = pcre2_match_data_create(32, NULL);
    long requests = (calls_arg > 0 ? calls_arg : 1000000) / (ROUTES / 2) + 1;
    double ns[64];
    long calls = 0, count = 0;
    uint64_t i0 = 0;
    for (int r = -1; r < reps; r++) {
        if (r == 0)
            i0 = insns();
        double t = now();
        calls = count = 0;
        for (long i = 0; i < requests; i++) {
            const char *path = paths[i % ROUTES];
            size_t len = strlen(path);
            for (int k = 0; k < ROUTES; k++) {
                calls++;
                if (pcre2_jit_match(codes[k], (PCRE2_SPTR)path, len, 0, 0, md, NULL) > 0) {
                    count++;
                    break;
                }
            }
        }
        if (r >= 0)
            ns[r] = (now() - t) / (double)calls;
    }
    if (i0 != 0)
        insns_per_call = (double)(insns() - i0) / (double)(reps * calls);
    report("php-router", ns, calls, count);
    pcre2_match_data_free(md);
    for (int k = 0; k < ROUTES; k++)
        pcre2_code_free(codes[k]);
}

int main(int argc, char **argv) {
    const char *only = NULL;
    for (int i = 1; i < argc; i++) {
        if (i + 1 < argc && strcmp(argv[i], "--lib") == 0)
            lib = argv[++i];
        else if (i + 1 < argc && strcmp(argv[i], "--reps") == 0)
            reps = atoi(argv[++i]);
        else if (i + 1 < argc && strcmp(argv[i], "--threads") == 0)
            nthreads = atoi(argv[++i]);
        else if (i + 1 < argc && strcmp(argv[i], "--calls") == 0)
            calls_arg = atol(argv[++i]);
        else if (i + 1 < argc && strcmp(argv[i], "--only") == 0)
            only = argv[++i];
        else {
            fprintf(stderr, "usage: registry-bench [--lib NAME] [--reps N] [--threads N] [--calls N] "
                            "[--only php|grep|php-router|haproxy-miss|haproxy-hit|haproxy-reuse-miss|haproxy-reuse-hit|varnish-miss|varnish-hit|crs]\n");
            return 1;
        }
    }
    if (reps < 1 || reps > 64 || nthreads < 1 || nthreads > MAXTHREADS)
        die("--reps is 1 to 64, --threads 1 to 256");
    if (only == NULL || strcmp(only, "php") == 0)
        php();
    if (only == NULL || strcmp(only, "grep") == 0)
        grep();
    if (only == NULL || strcmp(only, "php-router") == 0)
        php_router();
    static const struct {
        const char *name;
        int jit, hit, reuse, crs;
    } shapes[] = {
        {"haproxy-miss", 1, 0, 0, 0},
        {"haproxy-hit", 1, 1, 0, 0},
        {"haproxy-reuse-miss", 1, 0, 1, 0},
        {"haproxy-reuse-hit", 1, 1, 1, 0},
        {"varnish-miss", 0, 0, 0, 0},
        {"varnish-hit", 0, 1, 0, 0},
        {"crs", 1, 0, 0, 1},
    };
    for (size_t i = 0; i < sizeof shapes / sizeof shapes[0]; i++)
        if (only == NULL || strcmp(only, shapes[i].name) == 0)
            fresh(shapes[i].name, shapes[i].jit, shapes[i].hit, shapes[i].reuse, shapes[i].crs);
    return 0;
}
