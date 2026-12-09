/* tests/abi/cancel_callback.c: a thread cancelled inside the caller's own
code that cg-pcre2 calls back (ci/abi.sh, design 5.3 rules 1 and 9, ABI-019,
#356).

cg-pcre2 calls each callback (the match and DFA callouts, the substitute and
case callouts, pcre2_callout_enumerate's callback, the compile recursion
guard, a general context's malloc and free) with thread cancellation
disabled, and restores the caller's state when it returns. A cancel made
or pending inside the callback stays pending: the callback's cancellation
points return, the entry point finishes with its normal result, and the
thread is cancelled at its next cancellation point after the call.
libpcre2 instead unwinds the thread from inside the callback, through its
C frames; in cg-pcre2 that unwind would reach the entry point's guard() and
abort the process.

Each worker runs one entry point whose callback calls poke(): the first
poke cancels the thread (deferred), and every poke then calls
pthread_testcancel. After the entry point returns, the worker checks that
cancellation is enabled again and calls pthread_testcancel, which must end
it with PTHREAD_CANCELED. A worker records results only: printf is a
cancellation point.

One more worker starts with cancellation disabled; it must still be
disabled after a callout. Last, in forked children, a callout that unwinds
anyway (pthread_exit, or re-enabling cancellation before
pthread_testcancel) must abort the process (SIGABRT): nothing unwinds out
of an entry point.

Every check prints a line; the exit status is the number of failures. */

#define _GNU_SOURCE
#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>

#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>

#include "check.h"

/* The callback kinds a worker exercises. */
enum kind {
  MATCH_CALLOUT,
  DFA_CALLOUT,
  ENUMERATE,
  SUBSTITUTE_CALLOUT,
  CASE_CALLOUT,
  RECURSION_GUARD,
  MALLOC,
  FREE,
  KINDS
};

static const char *const names[KINDS] = {
    "match callout",      "DFA callout",  "callout_enumerate",
    "substitute callout", "case callout", "compile recursion guard",
    "general context malloc", "general context free"};

/* What a worker saw; read by main after the join. */
struct results {
  enum kind kind;
  int calls;        /* pokes: the callback ran (and survived) this often */
  int cancel_rc;    /* pthread_cancel(pthread_self()) in the first poke */
  int rc;           /* the entry point's result */
  char out[16];     /* pcre2_substitute's output */
  int returned;     /* the entry point returned */
  int enabled;      /* cancellation was enabled after it returned */
  int reached_end;  /* pthread_testcancel did not end the thread */
};

/* Called from inside every callback: cancel this thread once, then reach
   a cancellation point. */
static void poke(struct results *r) {
  if (r->calls++ == 0) r->cancel_rc = pthread_cancel(pthread_self());
  pthread_testcancel();
}

static int on_callout(pcre2_callout_block *b, void *data) {
  (void)b;
  poke(data);
  return 0;
}

static int on_enumerate(pcre2_callout_enumerate_block *b, void *data) {
  (void)b;
  poke(data);
  return 0;
}

static int on_substitute(pcre2_substitute_callout_block *b, void *data) {
  (void)b;
  poke(data);
  return 0;
}

/* ASCII upper-casing; the input and output may overlap. */
static PCRE2_SIZE on_case(PCRE2_SPTR input, PCRE2_SIZE len, PCRE2_UCHAR *o,
                          PCRE2_SIZE cap, int to, void *data) {
  (void)to;
  poke(data);
  if (len > cap) return len;
  memmove(o, input, len);
  for (PCRE2_SIZE i = 0; i < len; i++)
    if (o[i] >= 'a' && o[i] <= 'z') o[i] = (PCRE2_UCHAR)(o[i] - 'a' + 'A');
  return len;
}

static int on_guard(uint32_t depth, void *data) {
  (void)depth;
  poke(data);
  return 0;
}

/* The general context's data is the worker's results; which of malloc and
   free pokes depends on its kind. */
static void *on_malloc(size_t size, void *data) {
  struct results *r = data;
  if (r->kind == MALLOC) poke(r);
  return malloc(size);
}

static void on_free(void *block, void *data) {
  struct results *r = data;
  if (r->kind == FREE) poke(r);
  free(block);
}

static pcre2_code *compile(const char *pattern, uint32_t options,
                           pcre2_compile_context *cc) {
  int rc;
  PCRE2_SIZE off;
  return pcre2_compile((PCRE2_SPTR)pattern, PCRE2_ZERO_TERMINATED, options,
                       &rc, &off, cc);
}

/* Runs the entry point for r->kind; returns its result. */
static int run(struct results *r) {
  pcre2_match_context *mc = pcre2_match_context_create(NULL);
  pcre2_match_data *md = pcre2_match_data_create(4, NULL);
  pcre2_compile_context *cc;
  pcre2_general_context *gc;
  pcre2_code *re = NULL;
  PCRE2_SIZE outlen = sizeof r->out;
  int ws[64];
  int rc = -999;

  if (mc == NULL || md == NULL) goto done;
  switch (r->kind) {
    case MATCH_CALLOUT:
    case DFA_CALLOUT:
      re = compile("ab", PCRE2_AUTO_CALLOUT, NULL);
      if (re == NULL) break;
      pcre2_set_callout(mc, on_callout, r);
      rc = r->kind == MATCH_CALLOUT
               ? pcre2_match(re, (PCRE2_SPTR) "xab", 3, 0, 0, md, mc)
               : pcre2_dfa_match(re, (PCRE2_SPTR) "xab", 3, 0, 0, md, mc,
                                 ws, 64);
      break;
    case ENUMERATE:
      re = compile("(?C1)a(?C2)b", 0, NULL);
      if (re != NULL) rc = pcre2_callout_enumerate(re, on_enumerate, r);
      break;
    case SUBSTITUTE_CALLOUT:
      re = compile("a", 0, NULL);
      if (re == NULL) break;
      pcre2_set_substitute_callout(mc, on_substitute, r);
      rc = pcre2_substitute(re, (PCRE2_SPTR) "aaa", 3, 0,
                            PCRE2_SUBSTITUTE_GLOBAL, md, mc,
                            (PCRE2_SPTR) "b", 1, (PCRE2_UCHAR *)r->out,
                            &outlen);
      break;
    case CASE_CALLOUT:
      re = compile("(a+)", 0, NULL);
      if (re == NULL) break;
      pcre2_set_substitute_case_callout(mc, on_case, r);
      rc = pcre2_substitute(re, (PCRE2_SPTR) "xaay", 4, 0,
                            PCRE2_SUBSTITUTE_EXTENDED, md, mc,
                            (PCRE2_SPTR) "\\U$1", 4, (PCRE2_UCHAR *)r->out,
                            &outlen);
      break;
    case RECURSION_GUARD:
      cc = pcre2_compile_context_create(NULL);
      if (cc == NULL) break;
      pcre2_set_compile_recursion_guard(cc, on_guard, r);
      re = compile("((a))", 0, cc);
      rc = re != NULL;
      pcre2_compile_context_free(cc);
      break;
    case MALLOC:
    case FREE:
      /* The general context itself and a match data block come from its
         allocator, and go back to it. */
      gc = pcre2_general_context_create(on_malloc, on_free, r);
      if (gc == NULL) break;
      pcre2_match_data *own = pcre2_match_data_create(4, gc);
      rc = own != NULL;
      pcre2_match_data_free(own);
      pcre2_general_context_free(gc);
      break;
    case KINDS:
      break;
  }
done:
  pcre2_code_free(re);
  pcre2_match_data_free(md);
  pcre2_match_context_free(mc);
  return rc;
}

static void *worker(void *arg) {
  struct results *r = arg;
  int old = -1;

  r->rc = run(r);
  r->returned = 1;
  /* pthread_setcancelstate is no cancellation point. */
  pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, &old);
  pthread_setcancelstate(old, NULL);
  r->enabled = old == PTHREAD_CANCEL_ENABLE;
  pthread_testcancel(); /* the pending cancel ends the thread here */
  r->reached_end = 1;
  return NULL;
}

static void run_worker(enum kind kind, int want_rc, int min_calls,
                       const char *want_out) {
  pthread_t t;
  void *ret = NULL;
  struct results r;

  memset(&r, 0, sizeof r);
  r.kind = kind;
  r.cancel_rc = -1;
  printf("-- %s\n", names[kind]);
  CHECK(pthread_create(&t, NULL, worker, &r) == 0);
  CHECK(pthread_join(t, &ret) == 0);
  CHECK(ret == PTHREAD_CANCELED);
  CHECK(r.returned);
  CHECK(r.rc == want_rc);
  CHECK(r.calls >= min_calls);
  CHECK(r.cancel_rc == 0);
  CHECK(r.enabled);
  CHECK(!r.reached_end);
  if (want_out != NULL) CHECK(strcmp(r.out, want_out) == 0);
}

/* A worker that starts with cancellation disabled keeps it disabled. */
static void *disabled_worker(void *arg) {
  struct results *r = arg;
  int old = -1;

  pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, NULL);
  r->rc = run(r);
  r->returned = 1;
  pthread_setcancelstate(PTHREAD_CANCEL_ENABLE, &old);
  r->enabled = old == PTHREAD_CANCEL_ENABLE; /* must stay 0 */
  pthread_testcancel();
  r->reached_end = 1;
  return NULL;
}

static void run_disabled_worker(void) {
  pthread_t t;
  void *ret = NULL;
  struct results r;

  memset(&r, 0, sizeof r);
  r.kind = MATCH_CALLOUT;
  printf("-- match callout, cancellation disabled by the caller\n");
  CHECK(pthread_create(&t, NULL, disabled_worker, &r) == 0);
  CHECK(pthread_join(t, &ret) == 0);
  CHECK(ret == PTHREAD_CANCELED);
  CHECK(r.returned && r.rc == 1 && r.calls >= 2);
  CHECK(!r.enabled);
  CHECK(!r.reached_end);
}

/* Callouts that unwind anyway. */
static int exiting_callout(pcre2_callout_block *b, void *data) {
  (void)b;
  (void)data;
  pthread_exit(NULL);
}

static int reenabling_callout(pcre2_callout_block *b, void *data) {
  (void)b;
  (void)data;
  pthread_cancel(pthread_self());
  pthread_setcancelstate(PTHREAD_CANCEL_ENABLE, NULL);
  pthread_testcancel();
  return 0;
}

/* The callout the forked child's worker sets. */
static int (*unwinding_callout)(pcre2_callout_block *, void *);

static void *unwinding_worker(void *arg) {
  pcre2_code *re = compile("a(?C1)b", 0, NULL);
  pcre2_match_context *mc = pcre2_match_context_create(NULL);
  pcre2_match_data *md = pcre2_match_data_create(4, NULL);
  (void)arg;
  pcre2_set_callout(mc, unwinding_callout, NULL);
  pcre2_match(re, (PCRE2_SPTR) "ab", 2, 0, 0, md, mc);
  return NULL; /* not reached */
}

/* In a child: the callout's unwind must abort the process. */
static void run_unwinding(const char *label,
                          int (*callout)(pcre2_callout_block *, void *)) {
  int status = 0;
  pid_t pid;

  printf("-- %s (an abort message on stderr is expected)\n", label);
  fflush(stdout);
  unwinding_callout = callout;
  pid = fork();
  if (pid == 0) {
    struct rlimit no_core = {0, 0};
    pthread_t t;
    setrlimit(RLIMIT_CORE, &no_core);
    if (pthread_create(&t, NULL, unwinding_worker, NULL) == 0)
      pthread_join(t, NULL);
    _exit(0);
  }
  CHECK(pid > 0);
  CHECK(waitpid(pid, &status, 0) == pid);
  CHECK(WIFSIGNALED(status) && WTERMSIG(status) == SIGABRT);
}

int main(void) {
  run_worker(MATCH_CALLOUT, 1, 2, NULL);
  run_worker(DFA_CALLOUT, 1, 2, NULL);
  run_worker(ENUMERATE, 0, 2, NULL);
  run_worker(SUBSTITUTE_CALLOUT, 3, 3, "bbb");
  run_worker(CASE_CALLOUT, 1, 1, "xAAy");
  run_worker(RECURSION_GUARD, 1, 1, NULL);
  run_worker(MALLOC, 1, 2, NULL);
  run_worker(FREE, 1, 2, NULL);
  run_disabled_worker();
  run_unwinding("pthread_exit in a callout", exiting_callout);
  run_unwinding("cancellation re-enabled in a callout", reenabling_callout);
  return report();
}
