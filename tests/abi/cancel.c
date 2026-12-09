/* tests/abi/cancel.c: no pcre2_* call is a thread cancellation point
(ci/abi.sh, design 5.3, #313).

glibc acts on a pending pthread_cancel only when the thread reaches a
cancellation point (read, write, getrandom, pthread_testcancel, ...), by
unwinding it. libpcre2 makes no such call, so a thread cancelled while it
is inside pcre2_compile or pcre2_match finishes the call and is unwound at
its next cancellation point outside the library. VTest2 does this to its
syslog threads, which may be in `expect ~` (pcre2_compile, pcre2_match)
when the test ends. cg-pcre2 must behave the same: an unwind starting inside
cg-pcre2 would reach the catch_unwind of the entry point's guard(), and glibc
aborts the process ("FATAL: exception not rethrown").

Each worker thread cancels itself first (deferred, so the cancel stays
pending), then calls the library: compile and JIT compile, matches on the
linear engine, the VM and the DFA, substitute, a bytewise copy (the copy
cache), pcre2_code_copy and serialize. Only then does it call
pthread_testcancel, which must end it with PTHREAD_CANCELED. The first
worker runs before anything else touched the library in this process (its
lazily built state), the second in a fresh thread afterwards (per-thread
state). A worker records results only: printf is a cancellation point.

getrandom is a cancellation point only where glibc makes it a system call
(kernels without the vDSO getrandom, before Linux 6.11). So that the test
does not depend on the kernel, this program defines getrandom itself as
that fallback does: a cancellation point, then the system call. Rust's
std, which draws its hash keys from it, binds to it (its reference is
weak, for interposition).

Every check prints a line; the exit status is the number of failures. */

#define _GNU_SOURCE
#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>

#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/random.h>
#include <sys/syscall.h>
#include <unistd.h>

#include "check.h"

/* glibc's getrandom without the vDSO: a cancellation point. */
ssize_t getrandom(void *buffer, size_t length, unsigned int flags) {
  pthread_testcancel();
  return syscall(SYS_getrandom, buffer, length, flags);
}

/* What a worker saw; read by main after the join. */
struct results {
  int self_cancel;   /* pthread_cancel(pthread_self()) */
  int compiled;      /* the patterns compiled */
  int jit;           /* pcre2_jit_compile */
  int linear;        /* pcre2_jit_match of ^(.*)\.(.*)$, as haproxy */
  PCRE2_SIZE ov[6];  /* its ovector */
  int vm;            /* pcre2_match of a backreference (the VM) */
  int dfa;           /* pcre2_dfa_match */
  int subst;         /* pcre2_substitute */
  char out[64];      /* its output */
  int copy;          /* pcre2_match on a bytewise copy, original freed */
  int code_copy;     /* pcre2_match on pcre2_code_copy */
  int serialized;    /* encode then decode */
  int reached_end;   /* the worker got past every call */
};

static pcre2_code *compile(const char *pattern) {
  int rc;
  PCRE2_SIZE off;
  return pcre2_compile((PCRE2_SPTR)pattern, PCRE2_ZERO_TERMINATED, 0, &rc,
                       &off, NULL);
}

static int match(const pcre2_code *re, const char *s) {
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  int rc = md == NULL ? -999
                      : pcre2_match(re, (PCRE2_SPTR)s, strlen(s), 0, 0, md,
                                    NULL);
  pcre2_match_data_free(md);
  return rc;
}

static void *worker(void *arg) {
  struct results *r = arg;
  pcre2_code *map, *backref, *named, *alt, *again;
  pcre2_code *back[1];
  pcre2_match_data *md;
  PCRE2_SIZE n, size = 0, outlen;
  uint8_t *stream = NULL;
  void *bytes;
  int ws[64];

  r->self_cancel = pthread_cancel(pthread_self());

  map = compile("^(.*)\\.(.*)$");
  backref = compile("(a+)b\\1");
  named = compile("(?<word>fo+)");
  alt = compile("ab|abc");
  r->compiled = map != NULL && backref != NULL && named != NULL && alt != NULL;
  if (!r->compiled) return NULL;

  r->jit = pcre2_jit_compile(map, PCRE2_JIT_COMPLETE);
  md = pcre2_match_data_create(10, NULL);
  r->linear = pcre2_jit_match(map, (PCRE2_SPTR) "www.example.org", 15, 0, 0,
                              md, NULL);
  if (r->linear > 0) memcpy(r->ov, pcre2_get_ovector_pointer(md), sizeof r->ov);
  r->vm = pcre2_match(backref, (PCRE2_SPTR) "xaabaa", 6, 0, 0, md, NULL);
  r->dfa = pcre2_dfa_match(alt, (PCRE2_SPTR) "abc", 3, 0, 0, md, NULL, ws, 64);
  outlen = sizeof r->out;
  r->subst = pcre2_substitute(map, (PCRE2_SPTR) "example.org", 11, 0, 0, md,
                              NULL, (PCRE2_SPTR) "$1_AND_$2", 9,
                              (PCRE2_UCHAR *)r->out, &outlen);
  pcre2_match_data_free(md);

  /* A bytewise copy (VRE_export): the copy cache resolves it. */
  r->copy = -999;
  if (pcre2_pattern_info(named, PCRE2_INFO_SIZE, &n) == 0 &&
      (bytes = malloc(n)) != NULL) {
    memcpy(bytes, named, n);
    pcre2_code_free(named);
    r->copy = match(bytes, "xfoo");
    free(bytes);
  } else {
    pcre2_code_free(named);
  }

  again = pcre2_code_copy(backref);
  r->code_copy = again == NULL ? -999 : match(again, "aabaa");
  pcre2_code_free(again);

  r->serialized = -999;
  if (pcre2_serialize_encode((const pcre2_code **)&backref, 1, &stream, &size,
                             NULL) == 1 &&
      pcre2_serialize_decode(back, 1, stream, NULL) == 1) {
    r->serialized = match(back[0], "aba");
    pcre2_code_free(back[0]);
  }
  pcre2_serialize_free(stream);

  pcre2_code_free(map);
  pcre2_code_free(backref);
  pcre2_code_free(alt);
  r->reached_end = 1;
  pthread_testcancel(); /* the pending cancel ends the thread here */
  return NULL;
}

static void run_worker(const char *label) {
  pthread_t t;
  void *ret = NULL;
  struct results r;

  memset(&r, 0, sizeof r);
  printf("-- %s\n", label);
  CHECK(pthread_create(&t, NULL, worker, &r) == 0);
  CHECK(pthread_join(t, &ret) == 0);
  CHECK(ret == PTHREAD_CANCELED);
  CHECK(r.self_cancel == 0);
  CHECK(r.compiled);
  CHECK(r.jit == 0);
  CHECK(r.linear == 3);
  CHECK(r.ov[0] == 0 && r.ov[1] == 15 && r.ov[2] == 0 && r.ov[3] == 11 &&
        r.ov[4] == 12 && r.ov[5] == 15);
  CHECK(r.vm == 2);
  CHECK(r.dfa == 2);
  CHECK(r.subst == 1 && strcmp(r.out, "example_AND_org") == 0);
  CHECK(r.copy == 2);
  CHECK(r.code_copy == 2);
  CHECK(r.serialized == 2);
  CHECK(r.reached_end);
}

/* One match call as a fresh thread's first library call, with its cancel
   pending: pcre2_match and pcre2_jit_match prepare the thread only before
   the steps that may make a RandomState, so each such step is probed on a
   thread nothing else has prepared. The code objects and match data are
   made on the main thread. */
struct probe {
  int jit;                /* pcre2_jit_match, else pcre2_match */
  const pcre2_code *code;
  pcre2_match_data *md;
  uint32_t options;
  int rc;
  int reached_end;
  const char *subject; /* NULL: "/api/v1/users/42" */
};

static void *probe_thread(void *arg) {
  struct probe *p = arg;
  const char *s = p->subject != NULL ? p->subject : "/api/v1/users/42";
  pthread_cancel(pthread_self());
  p->rc = p->jit ? pcre2_jit_match(p->code, (PCRE2_SPTR)s, strlen(s), 0,
                                   p->options, p->md, NULL)
                 : pcre2_match(p->code, (PCRE2_SPTR)s, strlen(s), 0,
                               p->options, p->md, NULL);
  p->reached_end = 1;
  pthread_testcancel();
  return NULL;
}

static void run_probe(const char *label, struct probe *p, int want) {
  pthread_t t;
  void *ret = NULL;
  printf("-- probe: %s\n", label);
  CHECK(pthread_create(&t, NULL, probe_thread, p) == 0);
  CHECK(pthread_join(t, &ret) == 0);
  CHECK(ret == PTHREAD_CANCELED);
  CHECK(p->reached_end);
  CHECK(p->rc == want);
}

/* A bytewise copy of `code` that nothing has matched yet: its first match
   recompiles it into the copy cache (a RandomState). */
static void *unseen_copy(const pcre2_code *code) {
  PCRE2_SIZE n;
  void *bytes;
  if (pcre2_pattern_info(code, PCRE2_INFO_SIZE, &n) != 0) return NULL;
  bytes = malloc(n);
  if (bytes != NULL) memcpy(bytes, code, n);
  return bytes;
}

static void run_probes(void) {
  pcre2_code *route = compile("^/api/v1/users/(\\d+)$");
  pcre2_code *other = compile("^/api/v1/(users)/(\\d+)$");
  pcre2_code *plain = compile("^/api/v1/users/(\\d+)$"); /* no JIT */
  pcre2_code *ask = compile("EXPORT_SYMBOL(_GPL)?\\(");
  pcre2_code *gated = compile("^/api/v1/posts/(\\d+)$");
  pcre2_match_data *md = pcre2_match_data_create(4, NULL);
  void *copy1, *copy2;
  const char *s = "/api/v1/users/42";
  const char *other_route = "/teams/team-1";
  struct probe p;
  int i;

  CHECK(route != NULL && other != NULL && plain != NULL && ask != NULL &&
        gated != NULL && md != NULL);
  if (route == NULL || other == NULL || plain == NULL || ask == NULL ||
      gated == NULL || md == NULL)
    return;
  CHECK(pcre2_jit_compile(route, PCRE2_JIT_COMPLETE) == 0);
  CHECK(pcre2_jit_compile(other, PCRE2_JIT_COMPLETE) == 0);
  CHECK(pcre2_jit_compile(ask, PCRE2_JIT_COMPLETE) == 0);
  CHECK(pcre2_jit_compile(gated, PCRE2_JIT_COMPLETE) == 0);
  copy1 = unseen_copy(other);
  copy2 = unseen_copy(other);
  CHECK(copy1 != NULL && copy2 != NULL);

  /* A copy the copy cache has not seen, through pcre2_match: the lookup's
     prepare (resolve_found). */
  p = (struct probe){0, copy1, md, 0, 0, 0, NULL};
  run_probe("pcre2_match on an unseen copy", &p, 3); /* two groups */
  /* The same through pcre2_jit_match in a mode it did not record: its
     prepare before the lookup. */
  p = (struct probe){1, copy2, md, PCRE2_PARTIAL_HARD, 0, 0, NULL};
  run_probe("pcre2_jit_match, unrecorded mode, unseen copy", &p,
            PCRE2_ERROR_JIT_BADOPTION);
  /* A held pattern the matcher answers: the matcher's prepare. */
  CHECK(pcre2_match(plain, (PCRE2_SPTR)s, strlen(s), 0, 0, md, NULL) == 2);
  p = (struct probe){0, plain, md, 0, 0, 0, NULL};
  run_probe("pcre2_match, held pattern, the matcher", &p, 2);
  /* A held pattern its native code answers, where there is native code:
     no prepare, and nothing on the path may make a RandomState. */
  CHECK(pcre2_jit_match(route, (PCRE2_SPTR)s, strlen(s), 0, 0, md, NULL) == 2);
  p = (struct probe){1, route, md, 0, 0, 0, NULL};
  run_probe("pcre2_jit_match, held pattern, the native entry", &p, 2);

  /* A held pattern after pcre2_jit_compile whose first seven calls there
     built no automaton (its gate turned the subject away): the eighth,
     past the gate, asks for the one-pass entry's code and decides it,
     which builds the automaton (Regex::native_ask), so it asks after the
     matcher's prepare. */
  for (i = 0; i < 7; i++)
    CHECK(pcre2_match(ask, (PCRE2_SPTR)s, strlen(s), 0, 0, md, NULL) ==
          PCRE2_ERROR_NOMATCH);
  p = (struct probe){0, ask, md, 0, 0, 0, "EXPORT_SYMBOL("};
  run_probe("pcre2_match, held pattern, the ask after pcre2_jit_compile", &p,
            1);
  /* An anchored pattern whose eight calls after pcre2_jit_compile were all
     turned away by its gate: its entry opens with no code and gives back
     the first call past the gate (Linear::built), whose ask builds
     the automaton after the matcher's prepare. */
  for (i = 0; i < 8; i++)
    CHECK(pcre2_match(gated, (PCRE2_SPTR)other_route, strlen(other_route), 0,
                      0, md, NULL) == PCRE2_ERROR_NOMATCH);
  p = (struct probe){0, gated, md, 0, 0, 0, "/api/v1/posts/12"};
  run_probe("pcre2_match, held pattern, an entry with no code", &p, 2);

  free(copy1);
  free(copy2);
  pcre2_match_data_free(md);
  pcre2_code_free(route);
  pcre2_code_free(other);
  pcre2_code_free(plain);
  pcre2_code_free(ask);
  pcre2_code_free(gated);
}

int main(void) {
  /* No pcre2_* call before the first worker: it builds the library's
     process-wide state with its cancel pending. */
  run_worker("first use in the process");
  run_worker("a fresh thread");
  run_probes();
  return report();
}
