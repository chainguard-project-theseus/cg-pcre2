/* tests/robustness/alloc.c: allocation failure through a general
context's allocator (gate 11; tests/robustness/README.md).

For each entry point that allocates, a scenario makes its objects with a
working allocator, then makes the one call under test with the n-th
allocation failing, for n = 1, 2, 3, ... until the call makes fewer than
n allocations and so succeeds. Every failing call must return the error
libpcre2 returns there, leave the caller's objects usable (each scenario
uses them again after the failure) and give every block back to the
allocator. The answer after the sweep goes to stdout, which run.sh
compares between the libraries; how many calls failed goes to stderr,
since cg-pcre2 allocates only the outer blocks through this allocator
(ABI-006). */

#include "robust.h"

#include <stdint.h>
#include <stdlib.h>

static struct {
  int armed;   /* count allocations, and fail the fail_at-th */
  long count;  /* allocations while armed */
  long fail_at;
  int failed;  /* one allocation was refused */
  long live;   /* blocks handed out and not yet freed */
} A;

static void *fn_malloc(size_t size, void *data) {
  (void)data;
  if (A.armed && ++A.count == A.fail_at) {
    A.failed = 1;
    return NULL;
  }
  void *p = malloc(size);
  if (p != NULL) A.live++;
  return p;
}

static void fn_free(void *block, void *data) {
  (void)data;
  if (block != NULL) A.live--;
  free(block);
}

static void arm(void) { A.armed = 1; }
static void disarm(void) { A.armed = 0; }

/* A scenario returns OK with its answer in res, NOMEM when the call failed
   with an error libpcre2 returns for an allocation failure there, or BAD
   (after a FAIL line). */
enum { OK, NOMEM, BAD };
typedef int scenario(char *res, size_t len);

static pcre2_general_context *gc_new(void) {
  pcre2_general_context *gc = pcre2_general_context_create(fn_malloc, fn_free, NULL);
  if (gc == NULL) {
    printf("FAIL setup: general context\n");
    exit(1);
  }
  return gc;
}

static pcre2_code *compile_with(const char *pat, uint32_t opts, pcre2_general_context *gc) {
  pcre2_compile_context *cc = pcre2_compile_context_create(gc);
  int err;
  PCRE2_SIZE off;
  pcre2_code *re = pcre2_compile((PCRE2_SPTR)pat, PCRE2_ZERO_TERMINATED, opts, &err, &off, cc);
  pcre2_compile_context_free(cc);
  if (re == NULL) {
    printf("FAIL setup: compile of %s: %d\n", pat, err);
    exit(1);
  }
  return re;
}

/* Matches with a fresh match data from libc's allocator and writes rc and
   the first pair. */
static void answer(pcre2_code *re, const char *subj, size_t slen, char *res, size_t len) {
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  int rc = pcre2_match(re, (PCRE2_SPTR)subj, slen, 0, 0, md, NULL);
  PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
  snprintf(res, len, "rc %d at %zu..%zu", rc, rc > 0 ? (size_t)ov[0] : 0,
           rc > 0 ? (size_t)ov[1] : 0);
  pcre2_match_data_free(md);
}

/* The context constructors and copies: NULL is the error. */
static int sc_gcontext_create(char *res, size_t len) {
  arm();
  pcre2_general_context *gc = pcre2_general_context_create(fn_malloc, fn_free, NULL);
  disarm();
  if (gc == NULL) return NOMEM;
  pcre2_general_context_free(gc);
  snprintf(res, len, "ok");
  return OK;
}

static int sc_gcontext_copy(char *res, size_t len) {
  pcre2_general_context *gc = gc_new();
  arm();
  pcre2_general_context *c = pcre2_general_context_copy(gc);
  disarm();
  pcre2_general_context_free(c);
  pcre2_general_context_free(gc);
  if (c == NULL) return NOMEM;
  snprintf(res, len, "ok");
  return OK;
}

#define CONTEXT_SCENARIOS(kind)                                          \
  static int sc_ctx_##kind##_create(char *res, size_t len) {                 \
    pcre2_general_context *gc = gc_new();                                \
    arm();                                                               \
    pcre2_##kind##_context *c = pcre2_##kind##_context_create(gc);       \
    disarm();                                                            \
    pcre2_general_context_free(gc);                                      \
    if (c == NULL) return NOMEM;                                         \
    pcre2_##kind##_context_free(c);                                      \
    snprintf(res, len, "ok");                                            \
    return OK;                                                           \
  }                                                                      \
  static int sc_ctx_##kind##_copy(char *res, size_t len) {                   \
    pcre2_general_context *gc = gc_new();                                \
    pcre2_##kind##_context *c = pcre2_##kind##_context_create(gc);       \
    arm();                                                               \
    pcre2_##kind##_context *d = pcre2_##kind##_context_copy(c);          \
    disarm();                                                            \
    pcre2_##kind##_context_free(c);                                      \
    pcre2_general_context_free(gc);                                      \
    if (d == NULL) return NOMEM;                                         \
    pcre2_##kind##_context_free(d);                                      \
    snprintf(res, len, "ok");                                            \
    return OK;                                                           \
  }

CONTEXT_SCENARIOS(compile)
CONTEXT_SCENARIOS(match)
CONTEXT_SCENARIOS(convert)

/* pcre2_compile: NULL with PCRE2_ERROR_HEAP_FAILED. The long pattern makes
   libpcre2 allocate its parsed pattern and named group list on the heap
   too. */
static char long_pattern[8192];
static const char *cur_pattern;
static uint32_t cur_options;

static int sc_compile(char *res, size_t len) {
  pcre2_general_context *gc = gc_new();
  pcre2_compile_context *cc = pcre2_compile_context_create(gc);
  int err = 0;
  PCRE2_SIZE off = 0;
  arm();
  pcre2_code *re = pcre2_compile((PCRE2_SPTR)cur_pattern, PCRE2_ZERO_TERMINATED, cur_options,
                                 &err, &off, cc);
  disarm();
  pcre2_compile_context_free(cc);
  pcre2_general_context_free(gc);
  if (re == NULL) {
    if (err == PCRE2_ERROR_HEAP_FAILED) return NOMEM;
    FAIL("compile returned error %d at %zu, not PCRE2_ERROR_HEAP_FAILED", err, (size_t)off);
    return BAD;
  }
  uint32_t caps = 0;
  pcre2_pattern_info(re, PCRE2_INFO_CAPTURECOUNT, &caps);
  char m[96];
  answer(re, "xxabcabcz", 9, m, sizeof m);
  snprintf(res, len, "ok, %u group(s), %s", caps, m);
  pcre2_code_free(re);
  return OK;
}

/* pcre2_code_copy and pcre2_code_copy_with_tables: NULL. */
static int code_copy(char *res, size_t len, int tables) {
  pcre2_general_context *gc = gc_new();
  pcre2_code *re = compile_with("(?<n>a(b)c)+", 0, gc);
  arm();
  pcre2_code *c = tables ? pcre2_code_copy_with_tables(re) : pcre2_code_copy(re);
  disarm();
  pcre2_code_free(re);
  pcre2_general_context_free(gc);
  if (c == NULL) return NOMEM;
  answer(c, "xxabcabcz", 9, res, len);
  pcre2_code_free(c);
  return OK;
}
static int sc_code_copy(char *res, size_t len) { return code_copy(res, len, 0); }
static int sc_code_copy_with_tables(char *res, size_t len) { return code_copy(res, len, 1); }

/* The match data constructors: NULL. from_pattern with no general context
   allocates from the code's allocator. */
static int md_create(char *res, size_t len, int how) {
  pcre2_general_context *gc = gc_new();
  pcre2_code *re = compile_with("(a)(b)?", 0, gc);
  arm();
  pcre2_match_data *md = how == 0   ? pcre2_match_data_create(5, gc)
                         : how == 1 ? pcre2_match_data_create_from_pattern(re, gc)
                                    : pcre2_match_data_create_from_pattern(re, NULL);
  disarm();
  int rc = 0;
  if (md != NULL) {
    rc = pcre2_match(re, (PCRE2_SPTR) "xab", 3, 0, 0, md, NULL);
    pcre2_match_data_free(md);
  }
  pcre2_code_free(re);
  pcre2_general_context_free(gc);
  if (md == NULL) return NOMEM;
  snprintf(res, len, "ok, rc %d", rc);
  return OK;
}
static int sc_md_create(char *res, size_t len) { return md_create(res, len, 0); }
static int sc_md_from_pattern(char *res, size_t len) { return md_create(res, len, 1); }
static int sc_md_from_pattern_code(char *res, size_t len) { return md_create(res, len, 2); }

/* pcre2_match and pcre2_dfa_match: PCRE2_ERROR_NOMEMORY. The deep
   recursion makes libpcre2 grow its heap frames past the first block; the
   copied subject is one more allocation. After a failure the same match
   data must still match. */
static char deep_subject[4001];

static int do_match(char *res, size_t len, const char *pat, const char *subj, uint32_t opts,
                    int dfa) {
  pcre2_general_context *gc = gc_new();
  pcre2_code *re = compile_with(pat, 0, gc);
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, gc);
  pcre2_match_context *mc = pcre2_match_context_create(gc);
  int ws[1000];
  size_t slen = strlen(subj);
  arm();
  int rc = dfa ? pcre2_dfa_match(re, (PCRE2_SPTR)subj, slen, 0, opts, md, mc, ws, 1000)
               : pcre2_match(re, (PCRE2_SPTR)subj, slen, 0, opts, md, mc);
  disarm();
  int ret = OK;
  if (rc == PCRE2_ERROR_NOMEMORY) {
    ret = NOMEM;
    /* The match data is still usable. */
    rc = dfa ? pcre2_dfa_match(re, (PCRE2_SPTR)subj, slen, 0, opts, md, mc, ws, 1000)
             : pcre2_match(re, (PCRE2_SPTR)subj, slen, 0, opts, md, mc);
    if (rc == PCRE2_ERROR_NOMEMORY) {
      FAIL("match data unusable after a failed allocation");
      ret = BAD;
    }
  } else if (rc < 0 && rc != PCRE2_ERROR_NOMATCH) {
    FAIL("match returned %d under a failed allocation", rc);
    ret = BAD;
  }
  PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
  snprintf(res, len, "rc %d at %zu..%zu", rc, rc > 0 ? (size_t)ov[0] : 0,
           rc > 0 ? (size_t)ov[1] : 0);
  if (rc > 0 && (opts & PCRE2_COPY_MATCHED_SUBJECT) != 0) {
    /* The copy is the match data's own. */
    PCRE2_UCHAR buf[16];
    PCRE2_SIZE blen = sizeof buf;
    if (pcre2_substring_copy_bynumber(md, 0, buf, &blen) == 0) {
      size_t l = strlen(res);
      snprintf(res + l, len - l, " \"%s\"", (char *)buf);
    }
  }
  pcre2_match_context_free(mc);
  pcre2_match_data_free(md);
  pcre2_code_free(re);
  pcre2_general_context_free(gc);
  return ret;
}
static int sc_match(char *res, size_t len) {
  return do_match(res, len, "(a)(?:b|c)d", "xxacd", 0, 0);
}
static int sc_match_deep(char *res, size_t len) {
  return do_match(res, len, "^(a(?1)?b)$", deep_subject, 0, 0);
}
static int sc_match_copy(char *res, size_t len) {
  return do_match(res, len, "c(d)e", "abcdefg", PCRE2_COPY_MATCHED_SUBJECT, 0);
}
static int sc_dfa_match(char *res, size_t len) {
  return do_match(res, len, "(?=a(?1)?b)(a(?1)?b)", "xaaabbbz", 0, 1);
}

/* pcre2_jit_compile: PCRE2_ERROR_NOMEMORY, after which the code still
   matches (through the interpreter). */
static int sc_jit_compile(char *res, size_t len) {
  pcre2_general_context *gc = gc_new();
  pcre2_code *re = compile_with("(a|b)*c[d-f]+", 0, gc);
  arm();
  int rc = pcre2_jit_compile(re, PCRE2_JIT_COMPLETE);
  disarm();
  int ret = OK;
  if (rc == PCRE2_ERROR_NOMEMORY) {
    ret = NOMEM;
  } else if (rc != 0) {
    FAIL("jit_compile returned %d under a failed allocation", rc);
    ret = BAD;
  }
  answer(re, "xababcdefz", 10, res, len);
  pcre2_code_free(re);
  pcre2_general_context_free(gc);
  return ret;
}

/* pcre2_jit_stack_create: NULL. */
static int sc_jit_stack_create(char *res, size_t len) {
  pcre2_general_context *gc = gc_new();
  arm();
  pcre2_jit_stack *js = pcre2_jit_stack_create(32 * 1024, 512 * 1024, gc);
  disarm();
  pcre2_general_context_free(gc);
  if (js == NULL) return NOMEM;
  pcre2_jit_stack_free(js);
  snprintf(res, len, "ok");
  return OK;
}

/* pcre2_jit_match on JIT-compiled code: PCRE2_ERROR_NOMEMORY or none. */
static int sc_jit_match(char *res, size_t len) {
  pcre2_general_context *gc = gc_new();
  pcre2_code *re = compile_with("(a|b)*c[d-f]+", 0, gc);
  int jrc = pcre2_jit_compile(re, PCRE2_JIT_COMPLETE);
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, gc);
  arm();
  int rc = pcre2_jit_match(re, (PCRE2_SPTR) "xababcdefz", 10, 0, 0, md, NULL);
  disarm();
  int ret = OK;
  if (rc == PCRE2_ERROR_NOMEMORY) {
    ret = NOMEM;
    rc = pcre2_jit_match(re, (PCRE2_SPTR) "xababcdefz", 10, 0, 0, md, NULL);
  } else if (rc < 0 && rc != PCRE2_ERROR_NOMATCH) {
    FAIL("jit_match returned %d under a failed allocation", rc);
    ret = BAD;
  }
  PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
  snprintf(res, len, "jit %d, rc %d at %zu..%zu", jrc, rc, rc > 0 ? (size_t)ov[0] : 0,
           rc > 0 ? (size_t)ov[1] : 0);
  pcre2_match_data_free(md);
  pcre2_code_free(re);
  pcre2_general_context_free(gc);
  return ret;
}

/* pcre2_substitute: PCRE2_ERROR_NOMEMORY. With no match data it makes one
   from the code's allocator. */
static int substitute(char *res, size_t len, int own_md) {
  pcre2_general_context *gc = gc_new();
  pcre2_code *re = compile_with("(a)(b)?", 0, gc);
  pcre2_match_data *md = own_md ? pcre2_match_data_create_from_pattern(re, gc) : NULL;
  PCRE2_UCHAR out[64];
  PCRE2_SIZE olen = sizeof out;
  arm();
  int rc = pcre2_substitute(re, (PCRE2_SPTR) "xabyaz", 6, 0, PCRE2_SUBSTITUTE_GLOBAL | PCRE2_SUBSTITUTE_UNSET_EMPTY, md,
                            NULL,
                            (PCRE2_SPTR) "<$1|$2>", PCRE2_ZERO_TERMINATED, out, &olen);
  disarm();
  int ret = OK;
  if (rc == PCRE2_ERROR_NOMEMORY) {
    ret = NOMEM;
  } else if (rc < 0) {
    FAIL("substitute returned %d under a failed allocation", rc);
    ret = BAD;
  } else {
    snprintf(res, len, "rc %d \"%.*s\"", rc, (int)olen, (char *)out);
  }
  pcre2_match_data_free(md);
  pcre2_code_free(re);
  pcre2_general_context_free(gc);
  return ret;
}
static int sc_substitute(char *res, size_t len) { return substitute(res, len, 1); }
static int sc_substitute_no_md(char *res, size_t len) { return substitute(res, len, 0); }

/* pcre2_substring_get_* and pcre2_substring_list_get: PCRE2_ERROR_NOMEMORY,
   from the match data's allocator. */
static int substring_get(char *res, size_t len, int how) {
  pcre2_general_context *gc = gc_new();
  pcre2_code *re = compile_with("(?<n>a)(b)", 0, gc);
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, gc);
  int rc = pcre2_match(re, (PCRE2_SPTR) "xab", 3, 0, 0, md, NULL);
  PCRE2_UCHAR *s = NULL, **list = NULL;
  PCRE2_SIZE l = 0, *lens = NULL;
  arm();
  if (how == 0) rc = pcre2_substring_get_bynumber(md, 2, &s, &l);
  else if (how == 1) rc = pcre2_substring_get_byname(md, (PCRE2_SPTR) "n", &s, &l);
  else rc = pcre2_substring_list_get(md, &list, &lens);
  disarm();
  int ret = OK;
  if (rc == PCRE2_ERROR_NOMEMORY) {
    ret = NOMEM;
  } else if (rc != 0) {
    FAIL("substring get returned %d under a failed allocation", rc);
    ret = BAD;
  } else if (how < 2) {
    snprintf(res, len, "\"%.*s\" %zu", (int)l, (char *)s, (size_t)l);
    pcre2_substring_free(s);
  } else {
    snprintf(res, len, "\"%s\" \"%s\" \"%s\" %zu", (char *)list[0], (char *)list[1],
             (char *)list[2], (size_t)lens[0]);
    pcre2_substring_list_free(list);
  }
  pcre2_match_data_free(md);
  pcre2_code_free(re);
  pcre2_general_context_free(gc);
  return ret;
}
static int sc_substring_get_bynumber(char *res, size_t len) { return substring_get(res, len, 0); }
static int sc_substring_get_byname(char *res, size_t len) { return substring_get(res, len, 1); }
static int sc_substring_list_get(char *res, size_t len) { return substring_get(res, len, 2); }

/* pcre2_serialize_encode and _decode: PCRE2_ERROR_NOMEMORY. */
static int sc_serialize_encode(char *res, size_t len) {
  pcre2_general_context *gc = gc_new();
  const pcre2_code *codes[2] = {compile_with("a(b)c", 0, gc), compile_with("x+y", 0, gc)};
  uint8_t *bytes = NULL;
  PCRE2_SIZE size = 0;
  arm();
  int32_t rc = pcre2_serialize_encode(codes, 2, &bytes, &size, gc);
  disarm();
  int ret = OK;
  if (rc == PCRE2_ERROR_NOMEMORY) {
    ret = NOMEM;
  } else if (rc != 2) {
    FAIL("serialize_encode returned %d under a failed allocation", rc);
    ret = BAD;
  } else {
    snprintf(res, len, "rc %d", rc);
  }
  pcre2_serialize_free(bytes);
  pcre2_code_free((pcre2_code *)codes[0]);
  pcre2_code_free((pcre2_code *)codes[1]);
  pcre2_general_context_free(gc);
  return ret;
}

static int sc_serialize_decode(char *res, size_t len) {
  pcre2_general_context *gc = gc_new();
  const pcre2_code *codes[2] = {compile_with("a(b)c", 0, gc), compile_with("x+y", 0, gc)};
  uint8_t *bytes = NULL;
  PCRE2_SIZE size = 0;
  if (pcre2_serialize_encode(codes, 2, &bytes, &size, gc) != 2) {
    printf("FAIL setup: serialize_encode\n");
    exit(1);
  }
  pcre2_code *out[2] = {NULL, NULL};
  arm();
  int32_t rc = pcre2_serialize_decode(out, 2, bytes, gc);
  disarm();
  int ret = OK;
  if (rc == PCRE2_ERROR_NOMEMORY) {
    ret = NOMEM;
    if (out[0] != NULL || out[1] != NULL) {
      FAIL("serialize_decode left a code after PCRE2_ERROR_NOMEMORY");
      ret = BAD;
    }
  } else if (rc != 2) {
    FAIL("serialize_decode returned %d under a failed allocation", rc);
    ret = BAD;
  } else {
    char a[64], b[64];
    answer(out[0], "zabcz", 5, a, sizeof a);
    answer(out[1], "xxxy", 4, b, sizeof b);
    snprintf(res, len, "rc %d, %s; %s", rc, a, b);
  }
  pcre2_code_free(out[0]);
  pcre2_code_free(out[1]);
  pcre2_serialize_free(bytes);
  pcre2_code_free((pcre2_code *)codes[0]);
  pcre2_code_free((pcre2_code *)codes[1]);
  pcre2_general_context_free(gc);
  return ret;
}

/* pcre2_maketables: NULL. */
static int sc_maketables(char *res, size_t len) {
  pcre2_general_context *gc = gc_new();
  arm();
  const uint8_t *t = pcre2_maketables(gc);
  disarm();
  int ret = NOMEM;
  if (t != NULL) {
    snprintf(res, len, "ok, lcc['A'] %d", t['A']);
    pcre2_maketables_free(gc, t);
    ret = OK;
  }
  pcre2_general_context_free(gc);
  return ret;
}

/* pcre2_pattern_convert into a block it allocates: PCRE2_ERROR_NOMEMORY.
   POSIX extended syntax; cg-pcre2 has no glob converter (ABI-014). */
static int sc_pattern_convert(char *res, size_t len) {
  pcre2_general_context *gc = gc_new();
  pcre2_convert_context *cv = pcre2_convert_context_create(gc);
  PCRE2_UCHAR *buf = NULL;
  PCRE2_SIZE blen = 0;
  arm();
  int rc = pcre2_pattern_convert((PCRE2_SPTR) "a[[:digit:]]+(b|c)", PCRE2_ZERO_TERMINATED,
                                 PCRE2_CONVERT_POSIX_EXTENDED, &buf, &blen, cv);
  disarm();
  int ret = OK;
  if (rc == PCRE2_ERROR_NOMEMORY) {
    ret = NOMEM;
  } else if (rc != 0) {
    FAIL("pattern_convert returned %d under a failed allocation", rc);
    ret = BAD;
  } else {
    snprintf(res, len, "\"%s\" %zu", (char *)buf, (size_t)blen);
  }
  pcre2_converted_pattern_free(buf);
  pcre2_convert_context_free(cv);
  pcre2_general_context_free(gc);
  return ret;
}

#define MAX_N 100000

static void sweep(const char *name, scenario *fn) {
  char res[512] = "";
  int failed_calls = 0;
  long n;
  for (n = 1; n <= MAX_N; n++) {
    A.count = 0;
    A.fail_at = n;
    A.failed = 0;
    A.live = 0;
    res[0] = 0;
    int r = fn(res, sizeof res);
    if (A.live != 0) FAIL("%s, allocation %ld failing: %ld block(s) never freed", name, n, A.live);
    if (r == BAD) {
      printf("%s: stopped at allocation %ld\n", name, n);
      return;
    }
    if (r == NOMEM) {
      if (!A.failed) {
        FAIL("%s: an out-of-memory error with every allocation served", name);
        return;
      }
      failed_calls++;
      continue;
    }
    if (!A.failed) break; /* fewer than n allocations: the sweep is done */
  }
  if (n > MAX_N) {
    FAIL("%s: still allocating after %d allocations", name, MAX_N);
    return;
  }
  printf("%s: %s\n", name, res);
  fprintf(stderr, "%s: %d failing call(s), %ld allocation(s) in the call\n", name, failed_calls,
          n - 1);
}

int main(void) {
  say_library();
  setvbuf(stdout, NULL, _IOLBF, 0);

  memset(deep_subject, 'a', 2000);
  memset(deep_subject + 2000, 'b', 2000);

  /* 300 named groups, then a literal the subject holds. */
  size_t p = 0;
  for (int i = 0; i < 300; i++)
    p += (size_t)snprintf(long_pattern + p, sizeof long_pattern - p, "(?<g%d>x%d)?", i, i);
  snprintf(long_pattern + p, sizeof long_pattern - p, "abc");

  sweep("general_context_create", sc_gcontext_create);
  sweep("general_context_copy", sc_gcontext_copy);
  sweep("compile_context_create", sc_ctx_compile_create);
  sweep("compile_context_copy", sc_ctx_compile_copy);
  sweep("match_context_create", sc_ctx_match_create);
  sweep("match_context_copy", sc_ctx_match_copy);
  sweep("convert_context_create", sc_ctx_convert_create);
  sweep("convert_context_copy", sc_ctx_convert_copy);

  cur_pattern = "a(b)c";
  cur_options = 0;
  sweep("compile a(b)c", sc_compile);
  cur_pattern = long_pattern;
  sweep("compile 300 named groups", sc_compile);
  cur_pattern = "(?i)[\\p{L}\\d]+(?<=c)\\b";
  cur_options = PCRE2_UTF | PCRE2_UCP;
  sweep("compile utf ucp", sc_compile);
  cur_options = 0;

  sweep("code_copy", sc_code_copy);
  sweep("code_copy_with_tables", sc_code_copy_with_tables);
  sweep("match_data_create", sc_md_create);
  sweep("match_data_create_from_pattern", sc_md_from_pattern);
  sweep("match_data_create_from_pattern (code's allocator)", sc_md_from_pattern_code);
  sweep("match", sc_match);
  sweep("match deep recursion", sc_match_deep);
  sweep("match COPY_MATCHED_SUBJECT", sc_match_copy);
  sweep("dfa_match", sc_dfa_match);
  sweep("jit_compile", sc_jit_compile);
  sweep("jit_stack_create", sc_jit_stack_create);
  sweep("jit_match", sc_jit_match);
  sweep("substitute", sc_substitute);
  sweep("substitute (no match data)", sc_substitute_no_md);
  sweep("substring_get_bynumber", sc_substring_get_bynumber);
  sweep("substring_get_byname", sc_substring_get_byname);
  sweep("substring_list_get", sc_substring_list_get);
  sweep("serialize_encode", sc_serialize_encode);
  sweep("serialize_decode", sc_serialize_decode);
  sweep("maketables", sc_maketables);
  sweep("pattern_convert", sc_pattern_convert);
  return report();
}
