/* tests/robustness/libc-alloc/sweep.c: libc's own allocator failing
(gate 11; tests/robustness/libc-alloc.sh).

Run with fail.c in LD_PRELOAD. For each scenario, one call is made with
libc's n-th allocation failing, for n = 1, 2, 3, ... until the call makes
fewer than n allocations, each n in a child process of its own. The
scenario's objects are made before the call with a working allocator,
and its answer is read after it the same way. Each failing call must
return the error libpcre2 returns there, or give the answer it gives
with no failure. A child that aborts prints the failed allocation's
stack to stderr (`abort NAME N`, then `frame PATH OFFSET` lines), for
libc-alloc.sh to sort against its list. stdout gets each scenario's
answer, which libc-alloc.sh compares between the libraries. */

#include "../robust.h"

#include <pcre2posix.h>

#include <dlfcn.h>
#include <limits.h>
#include <signal.h>
#include <stdint.h>
#include <stdlib.h>
#include <sys/wait.h>
#include <unistd.h>

static void (*arm)(long);
static int (*disarm)(void);
static void **stack;
static int *depth;

static void on_abort(int sig) {
  (void)sig;
  char line[600];
  for (int i = 0; i < *depth; i++) {
    Dl_info d;
    if (dladdr(stack[i], &d) == 0 || d.dli_fname == NULL || strstr(d.dli_fname, "libpcre2-8") == NULL)
      continue;
    int k = snprintf(line, sizeof line, "frame %s %#lx\n", d.dli_fname,
                     (unsigned long)((char *)stack[i] - (char *)d.dli_fbase) - 1);
    if (k > 0 && write(2, line, (size_t)k) < 0) break;
  }
  _exit(99);
}

/* A scenario makes its objects, makes the one call between arm(n) and
   disarm(), and writes its answer to ans. It returns the call's
   result: an error code, or 0 for success. */
typedef int scenario(long n, char *ans, size_t len);

static pcre2_code *compile(const char *pat, uint32_t opts) {
  int err;
  PCRE2_SIZE off;
  pcre2_code *re = pcre2_compile((PCRE2_SPTR)pat, PCRE2_ZERO_TERMINATED, opts, &err, &off, NULL);
  if (re == NULL) {
    fprintf(stderr, "setup: compile of %s: %d\n", pat, err);
    exit(5);
  }
  return re;
}

/* rc and the first pair of a match of subj with re. */
static void match_answer(pcre2_code *re, const char *subj, uint32_t opts, char *ans, size_t len) {
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  int rc = pcre2_match(re, (PCRE2_SPTR)subj, strlen(subj), 0, opts, md, NULL);
  PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
  snprintf(ans, len, "rc %d at %zu..%zu", rc, rc > 0 ? (size_t)ov[0] : 0, rc > 0 ? (size_t)ov[1] : 0);
  pcre2_match_data_free(md);
}

/* The scenarios' pattern, subject and options. */
static const char *P, *S;
static uint32_t CO, MO;

static int sc_compile(long n, char *ans, size_t len) {
  int err;
  PCRE2_SIZE off;
  arm(n);
  pcre2_code *re = pcre2_compile((PCRE2_SPTR)P, PCRE2_ZERO_TERMINATED, CO, &err, &off, NULL);
  disarm();
  if (re == NULL) return err;
  match_answer(re, S, MO, ans, len);
  pcre2_code_free(re);
  return 0;
}

/* pcre2_compile of a pattern that does not compile: its error is the
   answer, so a failed allocation must give that error or
   PCRE2_ERROR_HEAP_FAILED, never another. */
static int sc_compile_err(long n, char *ans, size_t len) {
  int err;
  PCRE2_SIZE off;
  arm(n);
  pcre2_code *re = pcre2_compile((PCRE2_SPTR)P, PCRE2_ZERO_TERMINATED, CO, &err, &off, NULL);
  disarm();
  if (re != NULL) {
    snprintf(ans, len, "compiled");
    pcre2_code_free(re);
    return 0;
  }
  if (err == PCRE2_ERROR_HEAP_FAILED) return err;
  snprintf(ans, len, "error %d", err);
  return 0;
}

/* Compiles with the compile cache full, so that an admitted compile
   evicts: 160 patterns compiled twice fill it (64 entries), then a seen
   pattern is compiled 17 times under the failing allocator, of which a
   full cache admits one in 8, so at least two. */
static int sc_compile_cache_full(long n, char *ans, size_t len) {
  char pat[32];
  for (int i = 0; i < 160; i++) {
    snprintf(pat, sizeof pat, "fill%d[a-c]+x", i);
    pcre2_code_free(compile(pat, 0));
    pcre2_code_free(compile(pat, 0));
  }
  pcre2_code_free(compile(P, CO));
  int err;
  PCRE2_SIZE off;
  int rc = 0;
  arm(n);
  for (int k = 0; k < 17 && rc == 0; k++) {
    pcre2_code *re = pcre2_compile((PCRE2_SPTR)P, PCRE2_ZERO_TERMINATED, CO, &err, &off, NULL);
    if (re == NULL) rc = err;
    pcre2_code_free(re);
  }
  disarm();
  if (rc != 0) return rc;
  pcre2_code *re = compile(P, CO);
  match_answer(re, S, MO, ans, len);
  pcre2_code_free(re);
  return 0;
}

/* pcre2_match on a fresh code (its first use builds what the compile
   deferred) or, with `warm`, on one already used once. */
static int match_on(long n, char *ans, size_t len, int warm) {
  pcre2_code *re = compile(P, CO);
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  if (warm) pcre2_match(re, (PCRE2_SPTR)S, strlen(S), 0, MO, md, NULL);
  arm(n);
  int rc = pcre2_match(re, (PCRE2_SPTR)S, strlen(S), 0, MO, md, NULL);
  disarm();
  PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
  snprintf(ans, len, "rc %d at %zu..%zu", rc, rc > 0 ? (size_t)ov[0] : 0, rc > 0 ? (size_t)ov[1] : 0);
  pcre2_match_data_free(md);
  pcre2_code_free(re);
  return rc == PCRE2_ERROR_NOMEMORY ? rc : 0;
}
static int sc_match(long n, char *ans, size_t len) { return match_on(n, ans, len, 0); }
static int sc_match_warm(long n, char *ans, size_t len) { return match_on(n, ans, len, 1); }

/* pcre2_match with a match data last used with another code. */
static int sc_match_other(long n, char *ans, size_t len) {
  pcre2_code *a = compile("x(y)", 0);
  pcre2_code *re = compile(P, CO);
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(a, NULL);
  pcre2_match(a, (PCRE2_SPTR) "xy", 2, 0, 0, md, NULL);
  pcre2_match(re, (PCRE2_SPTR)S, strlen(S), 0, MO, md, NULL);
  arm(n);
  int rc = pcre2_match(a, (PCRE2_SPTR) "xy", 2, 0, 0, md, NULL);
  disarm();
  snprintf(ans, len, "rc %d", rc);
  pcre2_match_data_free(md);
  pcre2_code_free(re);
  pcre2_code_free(a);
  return rc == PCRE2_ERROR_NOMEMORY ? rc : 0;
}

static int sc_md_free(long n, char *ans, size_t len) {
  pcre2_code *re = compile(P, CO);
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  pcre2_match(re, (PCRE2_SPTR)S, strlen(S), 0, MO, md, NULL);
  arm(n);
  pcre2_match_data_free(md);
  disarm();
  pcre2_code_free(re);
  snprintf(ans, len, "ok");
  return 0;
}

/* pcre2_regcomp, then pcre2_regexec, each under the failing allocator.
   A failure is REG_ESPACE, which the scenario reports as NOMEM. */
static int sc_posix(long n, char *ans, size_t len) {
  regex_t r;
  regmatch_t m[2];
  arm(n);
  int rc = pcre2_regcomp(&r, P, REG_EXTENDED);
  int rc2 = rc == 0 ? pcre2_regexec(&r, S, 2, m, 0) : rc;
  disarm();
  if (rc == 0) pcre2_regfree(&r);
  if (rc == REG_ESPACE || rc2 == REG_ESPACE) return PCRE2_ERROR_NOMEMORY;
  snprintf(ans, len, "rc %d %d at %d..%d", rc, rc2, rc2 == 0 ? (int)m[0].rm_so : -1, rc2 == 0 ? (int)m[0].rm_eo : -1);
  return 0;
}

static int sc_dfa(long n, char *ans, size_t len) {
  pcre2_code *re = compile(P, CO);
  pcre2_match_data *md = pcre2_match_data_create(30, NULL);
  int ws[1000];
  arm(n);
  int rc = pcre2_dfa_match(re, (PCRE2_SPTR)S, strlen(S), 0, MO, md, NULL, ws, 1000);
  disarm();
  PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
  snprintf(ans, len, "rc %d at %zu..%zu", rc, rc > 0 ? (size_t)ov[0] : 0, rc > 0 ? (size_t)ov[1] : 0);
  pcre2_match_data_free(md);
  pcre2_code_free(re);
  return rc == PCRE2_ERROR_NOMEMORY ? rc : 0;
}

static int sc_jit_compile(long n, char *ans, size_t len) {
  pcre2_code *re = compile(P, CO);
  arm(n);
  int rc = pcre2_jit_compile(re, PCRE2_JIT_COMPLETE);
  disarm();
  char m[200];
  match_answer(re, S, MO, m, sizeof m);
  snprintf(ans, len, "jit %d %s", rc, m);
  pcre2_code_free(re);
  return rc == PCRE2_ERROR_NOMEMORY ? rc : 0;
}

static int sc_substitute(long n, char *ans, size_t len) {
  pcre2_code *re = compile(P, CO);
  PCRE2_UCHAR out[256];
  PCRE2_SIZE olen = sizeof out;
  arm(n);
  int rc = pcre2_substitute(re, (PCRE2_SPTR)S, PCRE2_ZERO_TERMINATED, 0,
                            PCRE2_SUBSTITUTE_GLOBAL | PCRE2_SUBSTITUTE_EXTENDED, NULL, NULL,
                            (PCRE2_SPTR) "<${1:+x:y}\\U$0>", PCRE2_ZERO_TERMINATED, out, &olen);
  disarm();
  if (rc >= 0) snprintf(ans, len, "rc %d %.*s", rc, (int)olen, (char *)out);
  pcre2_code_free(re);
  return rc == PCRE2_ERROR_NOMEMORY ? rc : 0;
}

static int sc_md_from_pattern(long n, char *ans, size_t len) {
  pcre2_code *re = compile(P, CO);
  arm(n);
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  disarm();
  int rc = PCRE2_ERROR_NOMEMORY;
  if (md != NULL) {
    snprintf(ans, len, "pairs %u", pcre2_get_ovector_count(md));
    pcre2_match_data_free(md);
    rc = 0;
  }
  pcre2_code_free(re);
  return rc;
}

static int sc_md_create(long n, char *ans, size_t len) {
  arm(n);
  pcre2_match_data *md = pcre2_match_data_create(10, NULL);
  disarm();
  if (md == NULL) return PCRE2_ERROR_NOMEMORY;
  snprintf(ans, len, "pairs %u", pcre2_get_ovector_count(md));
  pcre2_match_data_free(md);
  return 0;
}

static int sc_encode(long n, char *ans, size_t len) {
  pcre2_code *re = compile(P, CO);
  const pcre2_code *list[1] = {re};
  uint8_t *bytes;
  PCRE2_SIZE size;
  arm(n);
  int rc = pcre2_serialize_encode(list, 1, &bytes, &size, NULL);
  disarm();
  if (rc > 0) {
    snprintf(ans, len, "codes %d", pcre2_serialize_get_number_of_codes(bytes));
    pcre2_serialize_free(bytes);
  }
  pcre2_code_free(re);
  return rc < 0 ? rc : 0;
}

static int sc_decode(long n, char *ans, size_t len) {
  pcre2_code *re = compile(P, CO);
  const pcre2_code *list[1] = {re};
  uint8_t *bytes;
  PCRE2_SIZE size;
  if (pcre2_serialize_encode(list, 1, &bytes, &size, NULL) != 1) exit(5);
  pcre2_code_free(re);
  pcre2_code *out[1];
  arm(n);
  int rc = pcre2_serialize_decode(out, 1, bytes, NULL);
  disarm();
  pcre2_serialize_free(bytes);
  if (rc < 0) return rc;
  match_answer(out[0], S, MO, ans, len);
  pcre2_code_free(out[0]);
  return 0;
}

static int copy_with(long n, char *ans, size_t len, int tables) {
  pcre2_code *re = compile(P, CO);
  arm(n);
  pcre2_code *c = tables ? pcre2_code_copy_with_tables(re) : pcre2_code_copy(re);
  disarm();
  pcre2_code_free(re);
  if (c == NULL) return PCRE2_ERROR_NOMEMORY;
  match_answer(c, S, MO, ans, len);
  pcre2_code_free(c);
  return 0;
}
static int sc_copy(long n, char *ans, size_t len) { return copy_with(n, ans, len, 0); }
static int sc_copy_tables(long n, char *ans, size_t len) { return copy_with(n, ans, len, 1); }

static int sc_contexts(long n, char *ans, size_t len) {
  arm(n);
  pcre2_general_context *g = pcre2_general_context_create(NULL, NULL, NULL);
  pcre2_compile_context *c = pcre2_compile_context_create(NULL);
  pcre2_match_context *m = pcre2_match_context_create(NULL);
  pcre2_convert_context *v = pcre2_convert_context_create(NULL);
  disarm();
  int ok = g != NULL && c != NULL && m != NULL && v != NULL;
  pcre2_general_context_free(g);
  pcre2_compile_context_free(c);
  pcre2_match_context_free(m);
  pcre2_convert_context_free(v);
  if (!ok) return PCRE2_ERROR_NOMEMORY;
  snprintf(ans, len, "ok");
  return 0;
}

static int sc_maketables(long n, char *ans, size_t len) {
  arm(n);
  const uint8_t *t = pcre2_maketables(NULL);
  disarm();
  if (t == NULL) return PCRE2_ERROR_NOMEMORY;
  pcre2_maketables_free(NULL, t);
  snprintf(ans, len, "ok");
  return 0;
}

static int sc_convert(long n, char *ans, size_t len) {
  PCRE2_UCHAR *out = NULL;
  PCRE2_SIZE olen;
  arm(n);
  int rc = pcre2_pattern_convert((PCRE2_SPTR)P, PCRE2_ZERO_TERMINATED, PCRE2_CONVERT_GLOB, &out, &olen, NULL);
  disarm();
  if (rc != 0) return rc;
  snprintf(ans, len, "%.*s", (int)olen, (char *)out);
  pcre2_converted_pattern_free(out);
  return 0;
}

static int sc_substrings(long n, char *ans, size_t len) {
  pcre2_code *re = compile(P, CO);
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  pcre2_match(re, (PCRE2_SPTR)S, strlen(S), 0, MO, md, NULL);
  PCRE2_UCHAR *one;
  PCRE2_SIZE olen;
  PCRE2_UCHAR **list;
  arm(n);
  int rc = pcre2_substring_get_bynumber(md, 1, &one, &olen);
  int rc2 = rc == 0 ? pcre2_substring_list_get(md, &list, NULL) : rc;
  disarm();
  if (rc == 0) {
    snprintf(ans, len, "%.*s", (int)olen, (char *)one);
    pcre2_substring_free(one);
  }
  if (rc2 == 0) pcre2_substring_list_free(list);
  pcre2_match_data_free(md);
  pcre2_code_free(re);
  return rc != 0 ? rc : rc2;
}

static int sc_info(long n, char *ans, size_t len) {
  pcre2_code *re = compile(P, CO);
  uint32_t first = 0, min = 0;
  arm(n);
  int rc = pcre2_pattern_info(re, PCRE2_INFO_FIRSTCODETYPE, &first);
  int rc2 = pcre2_pattern_info(re, PCRE2_INFO_MINLENGTH, &min);
  disarm();
  snprintf(ans, len, "rc %d %d first %u min %u", rc, rc2, first, min);
  pcre2_code_free(re);
  return 0;
}

struct sc {
  const char *name;
  scenario *f;
  int nomem; /* the error a failing call returns, as libpcre2's */
  const char *pat;
  uint32_t co;
  const char *subj;
  uint32_t mo;
};

#define NOMEM PCRE2_ERROR_NOMEMORY
#define HEAP PCRE2_ERROR_HEAP_FAILED
static const struct sc SC[] = {
    {"compile-literal", sc_compile, HEAP, "abc", 0, "xabc", 0},
    {"compile-names", sc_compile, HEAP, "(?<n>a|b)+[c-x]*?\\d{2,5}(?=z)\\k<n>(?i:Q)", 0, "ab12zbq", 0},
    {"compile-dupnames", sc_compile, HEAP, "(?J)(?<n>a)|(?<n>b)\\k<n>", 0, "bb", 0},
    {"compile-utf", sc_compile, HEAP, "(?i)k\\x{212a}\\p{L}+[\\x{100}-\\x{2000}]", PCRE2_UTF, "kk\xc4\x80\xc4\x80", 0},
    {"compile-lookbehind-backref", sc_compile, HEAP, "(a)(?<=\\1)b", 0, "xab", 0},
    {"compile-lookbehind-backref-late", sc_compile_err, HEAP, "\\2(a)(?<=\\1)b", 0, "xab", 0},
    {"compile-recursion-cond", sc_compile, HEAP, "(?(R1)a|b)(c)", 0, "xbc", 0},
    {"compile-utf-dot", sc_compile, HEAP, "a.b", PCRE2_UTF | PCRE2_AUTO_CALLOUT, "xa\xc3\x80" "b", 0},
    {"compile-groups", sc_compile, HEAP, "(?<=ab|c)x(?<!q)(?(1)a|b)(a)(?1)(?R)?", 0, "abxba", 0},
    {"compile-verbs", sc_compile, HEAP, "a(*MARK:m)b(*SKIP)c|d(*PRUNE)(*THEN:t)e(?C1)f(?C\"s\")", 0, "abc", 0},
    {"compile-repeats", sc_compile, HEAP, "(a{2,100}|b+?c*)[^xyz]{3}(?>p|q)++\\bw+\\B$", PCRE2_CASELESS | PCRE2_MULTILINE, "aapqrpww", 0},
    {"compile-cache-full", sc_compile_cache_full, HEAP, "(q|r)+z", 0, "xqrz", 0},
    {"match-literal", sc_match, NOMEM, "abc", 0, "xxabcabcz", 0},
    {"match-groups", sc_match, NOMEM, "(a|ab)(c|bcd)(d*)\\1", 0, "xxabcdabz abcda", 0},
    {"match-backtrack", sc_match, NOMEM, "^(?:(a+)|b)+(?=c)\\w*?(?1)$", 0, "aabaaaacaaaa", 0},
    {"match-utf", sc_match, NOMEM, "(?i)\\p{Lu}+k", PCRE2_UTF, "xx\xc3\x80\xc3\x81K", 0},
    {"match-partial", sc_match, NOMEM, "abcd", 0, "xxab", PCRE2_PARTIAL_HARD},
    {"match-warm", sc_match_warm, NOMEM, "(a|ab)(c|bcd)(d*)", 0, "xxabcdabz", 0},
    {"match-other-code", sc_match_other, NOMEM, "(a|ab)(c|bcd)(d*)", 0, "xxabcdabz", 0},
    {"match-data-free", sc_md_free, NOMEM, "(a)(b)", 0, "xxab", 0},
    {"posix", sc_posix, NOMEM, "(a|b)+c", 0, "xxabc", 0},
    {"dfa-match", sc_dfa, NOMEM, "(a|ab)(c|bcd)", 0, "xxabcdabz", 0},
    {"dfa-match-utf", sc_dfa, NOMEM, "\\p{L}+(?=x)", PCRE2_UTF, "\xc3\x80\xc3\x81x", 0},
    {"jit-compile", sc_jit_compile, NOMEM, "(a|ab)(c|bcd)(d*)", 0, "xxabcdabz", 0},
    {"jit-compile-backtrack", sc_jit_compile, NOMEM, "^(?:(a+)|b)+(?=c)\\w*?(?1)$", 0, "aabaaaacaaaa", 0},
    {"substitute", sc_substitute, NOMEM, "(a)|b", 0, "xxabab", 0},
    {"match-data-from-pattern", sc_md_from_pattern, NOMEM, "(a)(b)", 0, "", 0},
    {"match-data-create", sc_md_create, NOMEM, "", 0, "", 0},
    {"serialize-encode", sc_encode, NOMEM, "(a|b)+c", 0, "", 0},
    {"serialize-decode", sc_decode, NOMEM, "(a|b)+c", 0, "xxabc", 0},
    {"code-copy", sc_copy, NOMEM, "(a|b)+c", 0, "xxabc", 0},
    {"code-copy-with-tables", sc_copy_tables, NOMEM, "(a|b)+c", 0, "xxabc", 0},
    {"contexts", sc_contexts, NOMEM, "", 0, "", 0},
    {"maketables", sc_maketables, NOMEM, "", 0, "", 0},
    {"pattern-convert", sc_convert, NOMEM, "*.c?[a-z]", 0, "", 0},
    {"substrings", sc_substrings, NOMEM, "(a)(b)?", 0, "xxab", 0},
    {"pattern-info", sc_info, NOMEM, "(a|b)+c", 0, "", 0},
};

/* The answer of scenario s with no failure (no call makes LONG_MAX
   allocations), from a child, as every run is, so that each starts from
   a process that has not called the library: its thread-locals and
   caches are made in the call under test. 0, or -1 after a FAIL line. */
static int baseline(const struct sc *s, char *want, size_t len) {
  int fds[2];
  if (pipe(fds) != 0) exit(5);
  fflush(stdout);
  fflush(stderr);
  pid_t pid = fork();
  if (pid < 0) exit(5);
  if (pid == 0) {
    close(fds[0]);
    char ans[256] = "";
    int rc = s->f(LONG_MAX, ans, sizeof ans);
    disarm();
    char out[300];
    int k = snprintf(out, sizeof out, "%d %s", rc, ans);
    if (k > 0 && write(fds[1], out, (size_t)k) < 0) _exit(6);
    _exit(0);
  }
  close(fds[1]);
  char buf[300] = "";
  ssize_t got = read(fds[0], buf, sizeof buf - 1);
  close(fds[0]);
  int status;
  waitpid(pid, &status, 0);
  int rc, used;
  if (got <= 0 || !WIFEXITED(status) || WEXITSTATUS(status) != 0) {
    FAIL("%s: the run with no failure exited %d", s->name, status);
    return -1;
  }
  buf[got] = 0;
  if (sscanf(buf, "%d %n", &rc, &used) < 1 || rc != 0) {
    FAIL("%s: %s with no failure", s->name, buf);
    return -1;
  }
  snprintf(want, len, "%s", buf + used);
  return 0;
}

/* Whether a dying child's stderr carries the message of a controlled
   abort: Rust's allocation-error handler, or glibc's when it cannot
   register a thread-local's destructor. */
static int known_abort(const char *err) {
  return strstr(err, "memory allocation of ") != NULL ||
         strstr(err, "Fatal glibc error: failed to register TLS destructor") != NULL;
}

/* Reads fd to its end into buf (len bytes, NUL-terminated). */
static void read_all(int fd, char *buf, size_t len) {
  size_t got = 0;
  ssize_t k;
  while (got + 1 < len && (k = read(fd, buf + got, len - 1 - got)) > 0) got += (size_t)k;
  buf[got] = 0;
  char sink[512];
  while (read(fd, sink, sizeof sink) > 0) {}
}

/* Runs scenario s with the n-th allocation failing, in a child.
   Returns 0 when the call made fewer than n allocations and answered as
   with no failure, 3 when it made fewer and answered otherwise (FAIL
   line written; the sweep ends), 1 when the n-th failed and the call
   answered as it must, and 2 on a failure or an abort. A controlled
   abort (SIGABRT after one of known_abort's messages) sets *aborted and
   goes to stderr with its stack for libc-alloc.sh to sort; any other
   death, a SIGSEGV or SIGBUS say, is a FAIL line. */
static int run_at(const struct sc *s, long n, const char *want, int *aborted) {
  int fds[2], errfds[2];
  if (pipe(fds) != 0 || pipe(errfds) != 0) exit(5);
  fflush(stdout);
  fflush(stderr);
  pid_t pid = fork();
  if (pid < 0) exit(5);
  if (pid == 0) {
    close(fds[0]);
    close(errfds[0]);
    if (dup2(errfds[1], 2) < 0) _exit(7);
    signal(SIGABRT, on_abort);
    char ans[256] = "";
    int rc = s->f(n, ans, sizeof ans);
    int reached = disarm();
    char out[300];
    int k = snprintf(out, sizeof out, "%d %d %s", reached, rc, ans);
    if (k > 0 && write(fds[1], out, (size_t)k) < 0) _exit(6);
    _exit(0);
  }
  close(fds[1]);
  close(errfds[1]);
  char buf[300] = "";
  ssize_t got = read(fds[0], buf, sizeof buf - 1);
  close(fds[0]);
  static char err[16384];
  read_all(errfds[0], err, sizeof err);
  close(errfds[0]);
  int status;
  waitpid(pid, &status, 0);
  *aborted = 0;
  fputs(err, stderr);
  if (WIFSIGNALED(status)) {
    FAIL("%s at n=%ld: killed by signal %d", s->name, n, WTERMSIG(status));
    return 2;
  }
  if (WIFEXITED(status) && WEXITSTATUS(status) == 99) {
    if (!known_abort(err)) {
      FAIL("%s at n=%ld: SIGABRT without Rust's or glibc's allocation-failure message", s->name, n);
      return 2;
    }
    *aborted = 1;
    fprintf(stderr, "abort %s %ld\n", s->name, n);
    return 2;
  }
  if (!WIFEXITED(status) || WEXITSTATUS(status) != 0 || got <= 0) {
    FAIL("%s at n=%ld: the child exited %d", s->name, n, status);
    return 2;
  }
  buf[got] = 0;
  int reached, rc, used;
  if (sscanf(buf, "%d %d %n", &reached, &rc, &used) < 2) {
    FAIL("%s at n=%ld: unreadable answer", s->name, n);
    return 2;
  }
  const char *ans = buf + used;
  if (!reached) {
    if (rc != 0 || strcmp(ans, want) != 0) {
      FAIL("%s without a failure: %d, %s (first run %s)", s->name, rc, ans, want);
      return 3;
    }
    return 0;
  }
  if (rc == s->nomem || (rc == 0 && strcmp(ans, want) == 0)) return 1;
  FAIL("%s at n=%ld: %d, %s; want %d or %s", s->name, n, rc, ans, s->nomem, want);
  return 2;
}

int main(void) {
  arm = (void (*)(long))dlsym(RTLD_DEFAULT, "failmalloc_arm");
  disarm = (int (*)(void))dlsym(RTLD_DEFAULT, "failmalloc_disarm");
  stack = (void **)dlsym(RTLD_DEFAULT, "failmalloc_stack");
  depth = (int *)dlsym(RTLD_DEFAULT, "failmalloc_depth");
  if (!arm || !disarm || !stack || !depth) {
    printf("FAIL setup: fail.c is not in LD_PRELOAD\n");
    return 1;
  }
  for (size_t i = 0; i < sizeof SC / sizeof SC[0]; i++) {
    const struct sc *s = &SC[i];
    P = s->pat;
    S = s->subj;
    CO = s->co;
    MO = s->mo;
    char want[256] = "";
    if (baseline(s, want, sizeof want) != 0) continue;
    long n, failed = 0, aborts = 0;
    for (n = 1; n < 100000; n++) {
      int aborted;
      int r = run_at(s, n, want, &aborted);
      if (r == 0 || r == 3) break;
      if (r == 1) failed++;
      aborts += aborted;
    }
    printf("%s: %s\n", s->name, want);
    fprintf(stderr, "%s: %ld call(s) failed as upstream's, %ld aborted\n", s->name, failed, aborts);
  }
  /* After the sweep, so that no child inherits a library call's setup. */
  say_library();
  /* The count of FAIL lines as a status could wrap to 0. */
  return report() != 0;
}
