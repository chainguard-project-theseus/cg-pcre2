/* tests/robustness/threads.c: concurrent calls (gate 12;
tests/robustness/README.md).

The answers of a single-threaded run are the reference. Then 16 threads
at once call the entry points on objects libpcre2 documents as
shareable (pcre2api(3), "Multithreading": a compiled code, JIT-compiled
or not, and contexts used read-only) and on objects of their own (match
data, copies, codes they compile and free), and every answer must equal
the reference. Each phase prints one line. */

#include "robust.h"

#include <pthread.h>
#include <stdint.h>
#include <stdlib.h>

#define THREADS 16
#define ROUNDS 3000

static const struct {
  const char *pat;
  uint32_t opts;
} pats[] = {
    {"hello", 0},
    {"(\\w+)@(\\w+)\\.com", 0},
    {"^(a+)+\\1$", 0},
    {"(?<year>\\d{4})-(?<mon>\\d\\d)", 0},
    {"(?i)caf\\x{e9}|\\p{Greek}+", PCRE2_UTF | PCRE2_UCP},
    {"(?=.*b)(?>a|b)*c(?<!x)", 0},
    {"(a|b)*?c[d-f]{2,}", 0},
    {"(\\((?:[^()]|(?1))*\\))", 0},
};
#define NPATS (sizeof pats / sizeof pats[0])

static const char *subjects[] = {
    "say hello there",
    "mail bob@example.com now",
    "aaaaaaaaaaaab",
    "date 2026-11-25",
    "CAF\xc3\x89 \xce\xb1\xce\xb2\xce\xb3",
    "abababc",
    "ababcdef",
    "f((a)(b(c)))x",
    "",
};
#define NSUBJ (sizeof subjects / sizeof subjects[0])

static pcre2_code *shared[NPATS];
static pcre2_code *shared_jit[NPATS];
static pcre2_compile_context *shared_cc;
static pcre2_match_context *shared_mc;
static char ref[NPATS][NSUBJ][3][128];

static pcre2_code *compile(int i, pcre2_compile_context *cc) {
  int err;
  PCRE2_SIZE off;
  pcre2_code *re = pcre2_compile((PCRE2_SPTR)pats[i].pat, PCRE2_ZERO_TERMINATED, pats[i].opts,
                                 &err, &off, cc);
  if (re == NULL) {
    printf("FAIL setup: compile %s: %d\n", pats[i].pat, err);
    exit(1);
  }
  return re;
}

/* The answer of one call: KIND 0 pcre2_match, 1 pcre2_jit_match, 2
   pcre2_substitute. */
static void run(pcre2_code *re, int kind, int s, pcre2_match_data *md, char *out, size_t len) {
  const char *subj = subjects[s];
  size_t sl = strlen(subj);
  int rc;
  if (kind == 2) {
    PCRE2_UCHAR buf[256];
    PCRE2_SIZE bl = sizeof buf;
    rc = pcre2_substitute(re, (PCRE2_SPTR)subj, sl, 0,
                          PCRE2_SUBSTITUTE_GLOBAL | PCRE2_SUBSTITUTE_UNSET_EMPTY, md, shared_mc,
                          (PCRE2_SPTR) "[$0]", 4, buf, &bl);
    snprintf(out, len, "%d %.*s", rc, rc >= 0 ? (int)bl : 0, (char *)buf);
    return;
  }
  rc = kind == 1 ? pcre2_jit_match(re, (PCRE2_SPTR)subj, sl, 0, 0, md, shared_mc)
                 : pcre2_match(re, (PCRE2_SPTR)subj, sl, 0, 0, md, shared_mc);
  PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
  int n = snprintf(out, len, "%d", rc);
  for (int k = 0; k < rc && n < (int)len; k++)
    n += snprintf(out + n, len - (size_t)n, " %zu,%zu", (size_t)ov[2 * k], (size_t)ov[2 * k + 1]);
}

static pcre2_code *code_for(int i, int kind) { return kind == 1 ? shared_jit[i] : shared[i]; }

static int phase;
static pthread_barrier_t start;
static int mismatches[THREADS];

static void check(int t, int i, int kind, int s, const char *got) {
  if (strcmp(got, ref[i][s][kind]) != 0) {
    if (mismatches[t]++ < 3)
      printf("FAIL thread %d, phase %d: %s on \"%s\" kind %d gave \"%s\", not \"%s\"\n", t, phase,
             pats[i].pat, subjects[s], kind, got, ref[i][s][kind]);
  }
}

static void *worker(void *arg) {
  int t = (int)(intptr_t)arg;
  char got[128];
  unsigned seed = (unsigned)t * 2654435761u;
  pthread_barrier_wait(&start);
  for (int r = 0; r < ROUNDS; r++) {
    seed = seed * 1103515245u + 12345u;
    int i = (int)((seed >> 8) % NPATS), s = (int)((seed >> 16) % NSUBJ);
    int kind = (int)((seed >> 4) % 3);
    switch (phase) {
    case 0: { /* shared codes, a match data of its own per call */
      pcre2_match_data *md = pcre2_match_data_create_from_pattern(code_for(i, kind), NULL);
      run(code_for(i, kind), kind, s, md, got, sizeof got);
      pcre2_match_data_free(md);
      break;
    }
    case 1: { /* a copy of a shared code, matched and freed */
      pcre2_code *c = pcre2_code_copy(code_for(i, kind));
      if (kind == 1) pcre2_jit_compile(c, PCRE2_JIT_COMPLETE);
      pcre2_match_data *md = pcre2_match_data_create_from_pattern(c, NULL);
      run(c, kind, s, md, got, sizeof got);
      pcre2_match_data_free(md);
      pcre2_code_free(c);
      break;
    }
    case 2: { /* the same patterns compiled at once with a shared context */
      pcre2_code *c = compile(i, shared_cc);
      if (kind == 1) pcre2_jit_compile(c, PCRE2_JIT_COMPLETE);
      pcre2_match_data *md = pcre2_match_data_create(20, NULL);
      run(c, kind, s, md, got, sizeof got);
      pcre2_match_data_free(md);
      pcre2_code_free(c);
      break;
    }
    case 3: { /* a bytewise copy (PCRE2_INFO_SIZE bytes), freed with free() */
      size_t size = 0;
      pcre2_pattern_info(shared[i], PCRE2_INFO_SIZE, &size);
      void *c = malloc(size);
      memcpy(c, shared[i], size);
      if (kind == 1) kind = 0;
      pcre2_match_data *md = pcre2_match_data_create(20, NULL);
      run(c, kind, s, md, got, sizeof got);
      pcre2_match_data_free(md);
      free(c);
      break;
    }
    case 4: { /* serialize and decode, then match the decoded code */
      const pcre2_code *list[1] = {shared[i]};
      uint8_t *bytes = NULL;
      PCRE2_SIZE size;
      pcre2_code *dec[1] = {NULL};
      if (pcre2_serialize_encode(list, 1, &bytes, &size, NULL) != 1 ||
          pcre2_serialize_decode(dec, 1, bytes, NULL) != 1) {
        snprintf(got, sizeof got, "serialize failed");
      } else {
        if (kind == 1) pcre2_jit_compile(dec[0], PCRE2_JIT_COMPLETE);
        pcre2_match_data *md = pcre2_match_data_create_from_pattern(dec[0], NULL);
        run(dec[0], kind, s, md, got, sizeof got);
        pcre2_match_data_free(md);
      }
      pcre2_code_free(dec[0]);
      pcre2_serialize_free(bytes);
      break;
    }
    }
    check(t, i, kind, s, got);
  }
  return NULL;
}

static const char *phase_names[] = {
    "shared codes", "copies of shared codes", "concurrent compiles", "bytewise copies",
    "serialize and decode",
};

int main(void) {
  say_library();
  setvbuf(stdout, NULL, _IOLBF, 0);
  shared_cc = pcre2_compile_context_create(NULL);
  shared_mc = pcre2_match_context_create(NULL);
  pcre2_set_match_limit(shared_mc, 100000);
  for (size_t i = 0; i < NPATS; i++) {
    shared[i] = compile((int)i, NULL);
    shared_jit[i] = compile((int)i, NULL);
    CHECK(pcre2_jit_compile(shared_jit[i], PCRE2_JIT_COMPLETE) == 0);
  }
  /* The reference, from this thread alone. */
  pcre2_match_data *md = pcre2_match_data_create(20, NULL);
  for (size_t i = 0; i < NPATS; i++)
    for (size_t s = 0; s < NSUBJ; s++)
      for (int k = 0; k < 3; k++) run(code_for((int)i, k), k, (int)s, md, ref[i][s][k], 128);
  pcre2_match_data_free(md);

  for (phase = 0; phase < 5; phase++) {
    pthread_t th[THREADS];
    memset(mismatches, 0, sizeof mismatches);
    pthread_barrier_init(&start, NULL, THREADS);
    for (int t = 0; t < THREADS; t++)
      if (pthread_create(&th[t], NULL, worker, (void *)(intptr_t)t) != 0) {
        printf("FAIL pthread_create\n");
        return 1;
      }
    for (int t = 0; t < THREADS; t++) pthread_join(th[t], NULL);
    pthread_barrier_destroy(&start);
    int bad = 0;
    for (int t = 0; t < THREADS; t++) bad += mismatches[t];
    if (bad) FAIL("%s: %d answer(s) differ from the single-threaded run", phase_names[phase], bad);
    printf("%s, %d threads x %d calls: %s\n", phase_names[phase], THREADS, ROUNDS,
           bad ? "differ" : "same answers");
  }
  for (size_t i = 0; i < NPATS; i++) {
    pcre2_code_free(shared[i]);
    pcre2_code_free(shared_jit[i]);
  }
  pcre2_compile_context_free(shared_cc);
  pcre2_match_context_free(shared_mc);
  return report();
}
