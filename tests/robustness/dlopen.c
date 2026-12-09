/* tests/robustness/dlopen.c: dlopen and dlclose cycles while the library
is used (gate 12; tests/robustness/README.md). robustness: dlopen (run.sh
links this test without -lpcre2-8, so the test's own dlopen is the only
reference to the library).

500 times, each from a new thread, and then 500 times from the main
thread, the test loads libpcre2-8.so.0, compiles, JIT-compiles and
matches, frees everything and unloads the library. Nothing may crash (in
a destructor, a thread-local's included) and the process may not grow by
more than 64 MiB.

After each cycle a probe opens the library with RTLD_NOLOAD and keeps
that handle while it reads whether the library is still mapped, then
closes it and probes again. libpcre2 is unmapped at every last dlclose,
so its cycles are real reloads. cg-pcre2's first call that sets one of
its thread-locals registers a destructor with glibc's
__cxa_thread_atexit_impl, and glibc keeps the library mapped while such
a destructor is pending (ABI-045). A worker's own dlclose leaves it
mapped; the worker runs its destructors when it exits, and the probe's
dlclose then unmaps it. The main thread's destructors run only at
process exit, so in the main-thread phase it is never unmapped. The
threads come first so that the main thread has not used the library when
they run. Each count must be as ABI-045 says for the library under test,
and a dlclose before any call that sets a thread-local must unmap either
library. */

#include <dlfcn.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>

static int failures;
#define FAIL(...)                                          \
  do {                                                     \
    printf("FAIL ");                                       \
    printf(__VA_ARGS__);                                   \
    printf(" (%s:%d)\n", __FILE__, __LINE__);              \
    failures++;                                            \
  } while (0)

#define LIB "libpcre2-8.so.0"

struct api {
  void *h;
  int (*config)(uint32_t, void *);
  pcre2_code *(*compile)(PCRE2_SPTR, PCRE2_SIZE, uint32_t, int *, PCRE2_SIZE *,
                         pcre2_compile_context *);
  int (*jit_compile)(pcre2_code *, uint32_t);
  pcre2_match_data *(*md_create)(const pcre2_code *, pcre2_general_context *);
  int (*match)(const pcre2_code *, PCRE2_SPTR, PCRE2_SIZE, PCRE2_SIZE, uint32_t,
               pcre2_match_data *, pcre2_match_context *);
  int (*jit_match)(const pcre2_code *, PCRE2_SPTR, PCRE2_SIZE, PCRE2_SIZE, uint32_t,
                   pcre2_match_data *, pcre2_match_context *);
  PCRE2_SIZE *(*ovector)(pcre2_match_data *);
  void (*md_free)(pcre2_match_data *);
  void (*code_free)(pcre2_code *);
};

#define SYM(field, name)                                   \
  do {                                                     \
    *(void **)&a->field = dlsym(a->h, name);               \
    if (a->field == NULL) return 0;                        \
  } while (0)

static int load(struct api *a) {
  a->h = dlopen(LIB, RTLD_NOW | RTLD_LOCAL);
  if (a->h == NULL) return 0;
  SYM(config, "pcre2_config_8");
  SYM(compile, "pcre2_compile_8");
  SYM(jit_compile, "pcre2_jit_compile_8");
  SYM(md_create, "pcre2_match_data_create_from_pattern_8");
  SYM(match, "pcre2_match_8");
  SYM(jit_match, "pcre2_jit_match_8");
  SYM(ovector, "pcre2_get_ovector_pointer_8");
  SYM(md_free, "pcre2_match_data_free_8");
  SYM(code_free, "pcre2_code_free_8");
  return 1;
}

/* One use of the library: returns 0 when every answer is right. */
static int use(struct api *a) {
  int err, bad = 0;
  PCRE2_SIZE off;
  static const char *subj = "mail bob@example.com now";
  pcre2_code *re = a->compile((PCRE2_SPTR) "(\\w+)@(\\w+)\\.com", PCRE2_ZERO_TERMINATED, 0,
                              &err, &off, NULL);
  if (re == NULL) return 1;
  pcre2_match_data *md = a->md_create(re, NULL);
  if (a->match(re, (PCRE2_SPTR)subj, strlen(subj), 0, 0, md, NULL) != 3) bad++;
  if (a->ovector(md)[0] != 5 || a->ovector(md)[1] != 20) bad++;
  if (a->jit_compile(re, PCRE2_JIT_COMPLETE) != 0) bad++;
  if (a->jit_match(re, (PCRE2_SPTR)subj, strlen(subj), 0, 0, md, NULL) != 3) bad++;
  a->md_free(md);
  a->code_free(re);
  return bad;
}

static long rss_kib(void) {
  FILE *f = fopen("/proc/self/status", "r");
  char line[256];
  long kib = -1;
  while (f != NULL && fgets(line, sizeof line, f) != NULL)
    if (sscanf(line, "VmRSS: %ld", &kib) == 1) break;
  if (f != NULL) fclose(f);
  return kib;
}

static int cycle(void) {
  struct api a;
  memset(&a, 0, sizeof a);
  if (!load(&a)) {
    if (a.h != NULL) dlclose(a.h);
    return -1;
  }
  int bad = use(&a);
  if (dlclose(a.h) != 0) bad++;
  return bad;
}

/* Whether the library is still mapped: a load that may not map it. Its
   dlclose may itself unmap the library, so it is the next dlclose. */
static int mapped(void) {
  void *h = dlopen(LIB, RTLD_NOW | RTLD_NOLOAD);
  if (h != NULL) dlclose(h);
  return h != NULL;
}

/* After a cycle: whether the library was still mapped, read with the
   probe's handle held, and whether it was still mapped after the
   probe's dlclose. */
static void probe(int *kept, int *survived) {
  void *h = dlopen(LIB, RTLD_NOW | RTLD_NOLOAD);
  if (h != NULL) {
    (*kept)++;
    dlclose(h);
  }
  if (mapped()) (*survived)++;
}

static void *thread_cycle(void *arg) {
  *(int *)arg = cycle();
  return NULL;
}

int main(void) {
  setvbuf(stdout, NULL, _IOLBF, 0);
  struct api a;
  memset(&a, 0, sizeof a);
  if (!load(&a)) {
    printf("FAIL cannot load %s: %s\n", LIB, dlerror());
    return 1;
  }
  char v[128];
  a.config(PCRE2_CONFIG_VERSION, v);
  fprintf(stderr, "library: %s\n", v);
  int cg = strstr(v, "(cg)") != NULL;
  dlclose(a.h);
  /* pcre2_config sets no thread-local, so this dlclose unmaps either. */
  if (mapped()) FAIL("mapped after a dlclose before any use");
  printf("unmapped by a dlclose before any use: %s\n", failures ? "no" : "yes");

  /* Warm up from threads, so the baseline holds what a first use keeps
     and the main thread has not used the library. */
  for (int i = 0; i < 20; i++) {
    pthread_t t;
    int r = -1;
    if (pthread_create(&t, NULL, thread_cycle, &r) == 0) pthread_join(t, NULL);
  }
  long before = rss_kib();
  int bad = 0, kept = 0, survived = 0;
  for (int i = 0; i < 500; i++) {
    pthread_t t;
    int r = -1;
    if (pthread_create(&t, NULL, thread_cycle, &r) != 0 || pthread_join(t, NULL) != 0 || r != 0)
      bad++;
    probe(&kept, &survived);
  }
  long mid = rss_kib();
  if (bad) FAIL("threads: %d of 500 cycles failed", bad);
  printf("dlopen, use, dlclose x500, each in a new thread: %s\n", bad ? "failed" : "ok");
  fprintf(stderr, "threads: mapped after %d of 500 cycles, and after %d probe dlcloses\n", kept,
          survived);
  /* ABI-045: cg-pcre2 outlives the worker's dlclose, not the next one. */
  if (kept != (cg ? 500 : 0)) FAIL("threads: mapped after %d of 500 cycles", kept);
  if (survived != 0) FAIL("threads: mapped after %d of 500 probe dlcloses", survived);
  printf("threads: unmapped by the first dlclose after the thread exits: %s\n",
         survived ? "no" : "yes");

  bad = 0;
  kept = 0;
  survived = 0;
  for (int i = 0; i < 500; i++) {
    if (cycle() != 0) bad++;
    probe(&kept, &survived);
  }
  long after = rss_kib();
  if (bad) FAIL("main thread: %d of 500 cycles failed", bad);
  printf("dlopen, use, dlclose x500 on the main thread: %s\n", bad ? "failed" : "ok");
  fprintf(stderr, "main thread: mapped after %d of 500 cycles, and after %d probe dlcloses\n",
          kept, survived);
  /* ABI-045: the main thread's destructors are pending until process
     exit, so cg-pcre2 stays mapped. */
  if (kept != (cg ? 500 : 0)) FAIL("main thread: mapped after %d of 500 cycles", kept);
  if (survived != (cg ? 500 : 0))
    FAIL("main thread: mapped after %d of 500 probe dlcloses", survived);
  fprintf(stderr, "RSS: %ld KiB before, %ld after the threads', %ld after the main thread's\n",
          before, mid, after);
  if (after - before > 64 * 1024) FAIL("the process grew by %ld KiB", after - before);
  printf("growth within 64 MiB: %s\n", after - before > 64 * 1024 ? "no" : "yes");
  printf("%s: %d failure(s)\n", failures ? "FAIL" : "PASS", failures);
  return failures;
}
