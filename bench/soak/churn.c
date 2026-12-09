/* bench/soak/churn.c: the soak's cache driver (README.md). It repeats, in
 * rounds, the calls that fill each cache the library keeps between calls,
 * each round with new subjects and some new patterns, so that a cache
 * without a bound grows with the rounds. Each MODE fills one cache, so a
 * growth names its cache:
 *
 *   reuse    one match data for 600 long-lived patterns in turn, half of
 *            them JIT-compiled (PHP's and Apache's use): the match data's
 *            code cache and own search caches, each code's cache pool
 *   dfa      a pattern whose lazy DFA has more states than its cache can
 *            hold, over new random subjects: the lazy DFA cache's bound
 *   churn    a new pattern each round, matched past the tiering window,
 *            with a match data made per call, then freed (Varnish's and
 *            HAProxy's use, compile churn): the code table, the thread
 *            cache of resolved code, the tiering state
 *   serial   a stream of 20 fixed patterns and one new one, encoded,
 *            decoded and used, each decoded code made lazily (libselinux's
 *            use): the decoded header state and its first use
 *   copy     a new pattern copied bytewise with memcpy, matched, then
 *            released with free() and never pcre2_code_free (Varnish's
 *            use), and a pcre2_code_copy: the bytewise-copy cache
 *   threads  a worker thread runs reuse rounds of its own all along, on
 *            patterns the main thread made, and each round a new thread
 *            runs one and exits: the per-thread caches, the pools'
 *            non-owner path and what a thread's exit gives back
 *
 * Usage: churn MODE MINUTES. Every minute it prints
 *   sample MINUTE RSS_KIB HWM_KIB ROUNDS
 * (this process's VmRSS and VmHWM, and the rounds finished in that
 * minute), and for round 1 and every 100th round `check ROUND HASH`, a
 * hash of every result that round saw (the worker thread's aside), which
 * is the same on any correct library. Subjects and new patterns come from
 * the round number alone. */
#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define NPAT 600
#define NSER 20

static pcre2_code *pats[NPAT];
static pcre2_code *dfa_pat;
static volatile int stopping; /* the worker thread stops */

static void die(const char *what) {
  fprintf(stderr, "churn: %s\n", what);
  exit(1);
}

/* A splitmix64 step: the subjects' and patterns' source. */
static uint64_t mix(uint64_t *s) {
  uint64_t z = (*s += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}

static void fold(uint64_t *h, uint64_t v) {
  *h ^= v;
  *h *= 0x100000001b3ULL;
}

/* subject: LEN bytes of words over ALPHA, from SEED. */
static void subject(char *buf, size_t len, uint64_t seed, const char *alpha) {
  size_t na = strlen(alpha);
  for (size_t i = 0; i < len; i++) {
    uint64_t r = mix(&seed);
    buf[i] = (r % 7 == 0) ? ' ' : alpha[(r >> 8) % na];
  }
}

static pcre2_code *compile(const char *p, uint32_t opts) {
  int err;
  PCRE2_SIZE off;
  pcre2_code *c = pcre2_compile((PCRE2_SPTR)p, PCRE2_ZERO_TERMINATED, opts, &err, &off, NULL);
  if (c == NULL) {
    fprintf(stderr, "churn: compile %s: error %d at %zu\n", p, err, (size_t)off);
    exit(1);
  }
  return c;
}

/* match: one call, its result folded into H (rc and the first pair). */
static void match(const pcre2_code *c, const char *s, size_t len, pcre2_match_data *md, int jit,
                  uint64_t *h) {
  int rc = jit ? pcre2_jit_match(c, (PCRE2_SPTR)s, len, 0, 0, md, NULL)
               : pcre2_match(c, (PCRE2_SPTR)s, len, 0, 0, md, NULL);
  fold(h, (uint64_t)(int64_t)rc);
  if (rc > 0) {
    PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
    fold(h, ov[0]);
    fold(h, ov[1]);
  }
}

/* The long-lived patterns: a mix of the features consumers use. */
static void make_patterns(void) {
  static const char *forms[] = {
      "^/api/v%d/(users|items|orders)/(\\d+)$",
      "(?i)bot|crawl|spider|slurp|agent%d",
      "\\b(?:item|entry)-%d-(\\d+)(?:-[a-z]+)?",
      "[a-f0-9]{8}-%d[a-f0-9]{3}",
      "(\\w+)@(\\w+)\\.com|id=%d",
      "^(?:GET|POST|PUT) /[a-z]+/%d",
      "\\p{Lu}\\p{Ll}+ %d",
      "(a|b|c)+d{2,}%d",
  };
  size_t nf = sizeof forms / sizeof forms[0];
  char buf[256];
  for (int i = 0; i < NPAT; i++) {
    snprintf(buf, sizeof buf, forms[i % nf], i);
    pats[i] = compile(buf, (i % nf) == 6 ? PCRE2_UTF | PCRE2_UCP : 0);
    if (i % 2 && pcre2_jit_compile(pats[i], PCRE2_JIT_COMPLETE) != 0) die("jit compile");
  }
  /* An unanchored search for it tracks which of the last 14 bytes were
   * an a: up to 2^14 DFA states, more than a lazy DFA cache holds. */
  dfa_pat = compile("a[ab]{13}d", 0);
}

/* One reuse round on match data MD over subjects from SEED. */
static void reuse_round(pcre2_match_data *md, uint64_t seed, uint64_t *h) {
  char s[2048];
  for (int i = 0; i < NPAT; i++) {
    uint64_t k = seed * NPAT + (uint64_t)i;
    size_t len = 64 + mix(&k) % (sizeof s - 64);
    subject(s, len, k, "abcdefgiklmnoprstuvwy0123456789/-@.=");
    match(pats[i], s, len, md, i % 2, h);
  }
}

static void dfa_round(pcre2_match_data *md, uint64_t round, uint64_t *h) {
  static char s[65536];
  uint64_t k = round ^ 0xdfa;
  for (size_t i = 0; i < sizeof s; i++) s[i] = (mix(&k) & 1) ? 'a' : 'b';
  /* A d, so a search runs to the end, and no match before it. */
  memcpy(s + sizeof s - 2, "cd", 2);
  match(dfa_pat, s, sizeof s, md, 0, h);
}

static void churn_round(uint64_t round, uint64_t *h) {
  char p[128], s[256];
  snprintf(p, sizeof p, "(?:item|entry)-%llu-(\\d+)(?:-[a-z]+)?", (unsigned long long)round);
  pcre2_code *c = compile(p, 0);
  for (int i = 0; i < 20; i++) {
    int n = snprintf(s, sizeof s, "x entry-%llu-%d-abc y", (unsigned long long)round, i);
    pcre2_match_data *md = pcre2_match_data_create_from_pattern(c, NULL);
    if (md == NULL) die("match data");
    match(c, s, (size_t)n, md, 0, h);
    pcre2_match_data_free(md);
  }
  pcre2_code_free(c);
}

static void serial_round(uint64_t round, uint64_t *h) {
  const pcre2_code *list[NSER + 1];
  pcre2_code *fresh;
  char p[128];
  for (int i = 0; i < NSER; i++) list[i] = pats[i * 7];
  snprintf(p, sizeof p, "^/file/%llu/[^/]+\\.(?:c|h)$", (unsigned long long)round);
  fresh = compile(p, 0);
  list[NSER] = fresh;
  uint8_t *bytes;
  PCRE2_SIZE size;
  if (pcre2_serialize_encode(list, NSER + 1, &bytes, &size, NULL) != NSER + 1) die("serialize encode");
  pcre2_code *got[NSER + 1];
  if (pcre2_serialize_decode(got, NSER + 1, bytes, NULL) != NSER + 1) die("serialize decode");
  char s[256];
  int n = snprintf(s, sizeof s, "/file/%llu/main.c", (unsigned long long)round);
  for (int i = 0; i <= NSER; i++) {
    pcre2_match_data *md = pcre2_match_data_create_from_pattern(got[i], NULL);
    if (md == NULL) die("match data");
    match(got[i], s, (size_t)n, md, 0, h);
    pcre2_match_data_free(md);
    pcre2_code_free(got[i]);
  }
  pcre2_serialize_free(bytes);
  pcre2_code_free(fresh);
}

static void copy_round(pcre2_match_data *md, uint64_t round, uint64_t *h) {
  char p[128], s[128];
  snprintf(p, sizeof p, "^(?:GET|HEAD) /v%llu/([a-z]+)", (unsigned long long)round);
  pcre2_code *c = compile(p, 0);
  size_t size;
  if (pcre2_pattern_info(c, PCRE2_INFO_SIZE, &size) != 0) die("pattern info");
  void *raw = malloc(size);
  if (raw == NULL) die("malloc");
  memcpy(raw, c, size);
  int n = snprintf(s, sizeof s, "GET /v%llu/index", (unsigned long long)round);
  match(raw, s, (size_t)n, md, 0, h);
  free(raw);
  pcre2_code *dup = pcre2_code_copy(c);
  if (dup == NULL) die("code copy");
  match(dup, s, (size_t)n, md, 0, h);
  pcre2_code_free(dup);
  pcre2_code_free(c);
}

static void *worker(void *arg) {
  (void)arg;
  pcre2_match_data *md = pcre2_match_data_create(32, NULL);
  if (md == NULL) die("match data");
  uint64_t h = 0;
  for (uint64_t r = 1; !stopping; r++) {
    reuse_round(md, (r << 20) ^ 0x5eed, &h);
  }
  pcre2_match_data_free(md);
  return NULL;
}

/* A short-lived thread's round: ARG holds its seed in and its hash out. */
static void *brief(void *arg) {
  uint64_t *io = arg;
  pcre2_match_data *md = pcre2_match_data_create(32, NULL);
  if (md == NULL) die("match data");
  uint64_t h = 0xcbf29ce484222325ULL;
  reuse_round(md, io[0], &h);
  io[1] = h;
  pcre2_match_data_free(md);
  return NULL;
}

static long status_kib(const char *key) {
  FILE *f = fopen("/proc/self/status", "r");
  char line[256];
  long v = -1;
  size_t kl = strlen(key);
  if (f == NULL) return -1;
  while (fgets(line, sizeof line, f))
    if (strncmp(line, key, kl) == 0) v = strtol(line + kl, NULL, 10);
  fclose(f);
  return v;
}

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec + t.tv_nsec / 1e9;
}

static const char *modes[] = {"reuse", "dfa", "compile", "serial", "copy", "threads"};

int main(int argc, char **argv) {
  int mode = -1;
  for (int i = 0; argc == 3 && i < 6; i++)
    if (strcmp(argv[1], modes[i]) == 0) mode = i;
  if (mode < 0 || atoi(argv[2]) <= 0)
    die("usage: churn reuse|dfa|compile|serial|copy|threads MINUTES");
  int minutes = atoi(argv[2]);
  setvbuf(stdout, NULL, _IOLBF, 0);
  make_patterns();
  pthread_t w;
  if (mode == 5 && pthread_create(&w, NULL, worker, NULL) != 0) die("thread");
  pcre2_match_data *md = pcre2_match_data_create(32, NULL);
  if (md == NULL) die("match data");
  double next = now() + 60;
  uint64_t rounds = 0;
  int minute = 0;
  for (uint64_t r = 1; minute < minutes; r++) {
    uint64_t h = 0xcbf29ce484222325ULL;
    switch (mode) {
      case 0: reuse_round(md, r, &h); break;
      case 1: dfa_round(md, r, &h); break;
      case 2: churn_round(r, &h); break;
      case 3: serial_round(r, &h); break;
      case 4: copy_round(md, r, &h); break;
      default: {
        pthread_t b;
        uint64_t io[2] = {r ^ 0xb1ef, 0};
        if (pthread_create(&b, NULL, brief, io) != 0) die("thread");
        pthread_join(b, NULL);
        h = io[1];
      }
    }
    if (r == 1 || r % 100 == 0) printf("check %llu %016llx\n", (unsigned long long)r, (unsigned long long)h);
    rounds++;
    if (now() >= next) {
      minute++;
      printf("sample %d %ld %ld %llu\n", minute, status_kib("VmRSS:"), status_kib("VmHWM:"),
             (unsigned long long)rounds);
      rounds = 0;
      next += 60;
    }
  }
  if (mode == 5) {
    stopping = 1;
    pthread_join(w, NULL);
  }
  pcre2_match_data_free(md);
  for (int i = 0; i < NPAT; i++) pcre2_code_free(pats[i]);
  pcre2_code_free(dfa_pat);
  return 0;
}
