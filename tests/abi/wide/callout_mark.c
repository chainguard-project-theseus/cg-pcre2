/* tests/abi/wide/callout_mark.c: pcre2_get_mark after a callout ends the
match (ci/abi.sh, #1763).

A multi-width program (PCRE2_CODE_UNIT_WIDTH 0, linked with -lpcre2-8
-lpcre2-16 -lpcre2-32). A callout that returns PCRE2_ERROR_NOMATCH ends the
match with "no match", and pcre2api says pcre2_get_mark then gives the last
mark name encountered: libpcre2 10.49 sets the match data's mark from its
nomatch_mark for every result but a match, so another negative return keeps
it too. Each row runs at each width through pcre2_match before JIT
compilation, then through pcre2_match and pcre2_jit_match after it, on a
match data whose mark an earlier match set. The errors pcre2_match gives
before its first attempt (a UTF check error, PCRE2_ERROR_BADUTFOFFSET,
PCRE2_ERROR_BADOFFSETLIMIT, the early PCRE2_ERROR_HEAPLIMIT, partial
matching with PCRE2_ENDANCHORED) leave that earlier mark, as libpcre2
10.49's do (#1766), when the call's pattern set it; another pattern's mark
is dropped (OTHERS_MARK). pcre2_dfa_match's errors before its first
attempt (the same, PCRE2_ERROR_DFA_UINVALID_UTF and PCRE2_ERROR_DFA_BADRESTART)
do the same, and every result after it, a callout's return of those codes
included, leaves none (#1770). A depth limit of 0 or 1 trips before the
pattern's first item, so no callout is called and no mark is seen
(#1775). Under a match limit of 1 each library gives its own answer
(ABI-051, #2498). Built against Wolfi's libpcre2 (cc -DUPSTREAM ...
-lpcre2-8 -lpcre2-16 -lpcre2-32), every check passes too. Every check prints a line; the exit status is the number of
failures. */

#define PCRE2_CODE_UNIT_WIDTH 0
#include <pcre2.h>

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "../check.h"

/* What the callout returns: 1 (fail here) at a start before `from`, then 0
   for the calls before the `nth`, and `rc` from it on. */
struct plan {
  int rc;
  size_t from;
  int nth;
  int calls;
};

struct row {
  const char *pattern;
  uint32_t compile;
  const char *subject; /* \xff is one code unit */
  uint32_t match;
  int rc, nth;
  size_t from;
  int want_rc;
  const char *want_mark; /* NULL for none */
};

static const struct row rows[] = {
    /* The issue's case, and the other verbs that set a mark. */
    {"(*MARK:mk)a(?C1)b", 0, "xab", 0, PCRE2_ERROR_NOMATCH, 1, 0, PCRE2_ERROR_NOMATCH, "mk"},
    {"(*PRUNE:p)a(?C1)b", 0, "xab", 0, PCRE2_ERROR_NOMATCH, 1, 0, PCRE2_ERROR_NOMATCH, "p"},
    {"a(*THEN:t)(?C1)b", 0, "xab", 0, PCRE2_ERROR_NOMATCH, 1, 0, PCRE2_ERROR_NOMATCH, "t"},
    {"a(*COMMIT:c)(?C1)b", 0, "xab", 0, PCRE2_ERROR_NOMATCH, 1, 0, PCRE2_ERROR_NOMATCH, "c"},
    /* (*SKIP:NAME) sets none. */
    {"(*SKIP:s)a(?C1)b", 0, "xab", 0, PCRE2_ERROR_NOMATCH, 1, 0, PCRE2_ERROR_NOMATCH, NULL},
    /* A mark from an earlier start, kept through the starts after it. */
    {"(*MARK:A)x(?C1)y|(?C2)", 0, "xqab", 0, PCRE2_ERROR_NOMATCH, 1, 1, PCRE2_ERROR_NOMATCH, "A"},
    {"(*MARK:A)x(?C1)y|(*MARK:B)a(?C2)", 0, "xqab", 0, PCRE2_ERROR_NOMATCH, 1, 1,
     PCRE2_ERROR_NOMATCH, "B"},
    /* Only start 0 runs the mark; start 1 fails at x and aborts in (?C1). */
    {"x(*MARK:A)y|(?C1)", 0, "xqab", 0, PCRE2_ERROR_NOMATCH, 1, 1, PCRE2_ERROR_NOMATCH, "A"},
    /* A callout before any mark: none, not the earlier match's. */
    {"(?C1)(*MARK:mk)ab", 0, "xab", 0, PCRE2_ERROR_NOMATCH, 1, 0, PCRE2_ERROR_NOMATCH, NULL},
    /* Other negative returns keep it too. */
    {"(*MARK:mk)a(?C1)b", 0, "xab", 0, -20, 1, 0, -20, "mk"},
    {"(*MARK:mk)a(?C1)b", 0, "xab", 0, PCRE2_ERROR_CALLOUT, 1, 0, PCRE2_ERROR_CALLOUT, "mk"},
    /* A positive return that leaves no match (as before #1763). */
    {"(*MARK:mk)a(?C1)b", 0, "xab", 0, 1, 1, 0, PCRE2_ERROR_NOMATCH, "mk"},
    /* Automatic callouts: the second is after the mark. */
    {"(*MARK:mk)ab", PCRE2_AUTO_CALLOUT, "xab", 0, PCRE2_ERROR_NOMATCH, 2, 0, PCRE2_ERROR_NOMATCH,
     "mk"},
    /* Partial matching. */
    {"(*MARK:mk)ab(?C1)c", 0, "xab", PCRE2_PARTIAL_HARD, PCRE2_ERROR_NOMATCH, 1, 0,
     PCRE2_ERROR_NOMATCH, "mk"},
    {"(*MARK:mk)ab(?C1)c", 0, "xab", PCRE2_PARTIAL_SOFT, PCRE2_ERROR_NOMATCH, 1, 0,
     PCRE2_ERROR_NOMATCH, "mk"},
    /* PCRE2_MATCH_INVALID_UTF (an invalid sequence at 8 bits). */
    {"(*MARK:mk)a(?C1)b", PCRE2_UTF | PCRE2_MATCH_INVALID_UTF, "\xffxab", 0, PCRE2_ERROR_NOMATCH,
     1, 0, PCRE2_ERROR_NOMATCH, "mk"},
};

#define NROWS (sizeof rows / sizeof rows[0])

/* #1775: depth limits of 0, 1 and 2. libpcre2 10.49's attempt holds two
   frames before the pattern's first item (its first and the pattern's
   outer group's), so limits of 0 and 1 trip there, after the match
   limit's check, with no mark and no callout; a call whose start-of-match
   optimizations make no attempt does not trip them. cg-pcre2 does the
   same at its first attempt, on the VM and (which sends such a limit to
   the VM) the linear engine. At 2 the limits trip at different counts
   (ABI-004): cg-pcre2 counts the frames its backtracking pushes.
   libpcre2's JIT ignores the depth limit; cg-pcre2's JIT code gives its
   interpreter's answer (ABI-008).

   Each row runs through pcre2_match before JIT compilation, through
   pcre2_match on JIT code and (but for ENDANCHORED, which
   pcre2_jit_match does not take) through pcre2_jit_match. On cg-pcre2
   all three give `want`; under -DUPSTREAM the first gives `up` and the
   second `jit` (pcre2_jit_match is not run there). `calls` counts the
   callout function's calls, set when `hook` is 1 to return `hook_rc`. */
struct drow {
  const char *pattern;
  const char *subject;
  /* match: 1 keeps the default match limit, 0 sets 0 and M1 sets 1 */
  uint32_t depth, match;
  uint32_t options;
  int hook, hook_rc;
  int want_rc;
  const char *want_mark;
  int want_calls;
  int up_rc;
  const char *up_mark;
  int up_calls;
  int jit_rc;
  const char *jit_mark;
  int jit_calls;
};

#define DL PCRE2_ERROR_DEPTHLIMIT
#define ML PCRE2_ERROR_MATCHLIMIT
#define EA PCRE2_ENDANCHORED
#define CO PCRE2_ERROR_CALLOUT
#define M1 2

static const struct drow drows[] = {
    /* No mark is seen. */
    {"(*MARK:mk)a", "a", 0, 1, 0, 0, 0, DL, NULL, 0, DL, NULL, 0, 1, "mk", 0},
    {"(*MARK:mk)(a)", "a", 0, 1, 0, 0, 0, DL, NULL, 0, DL, NULL, 0, 2, "mk", 0},
    {"(*MARK:mk)b|a", "a", 0, 1, 0, 0, 0, DL, NULL, 0, DL, NULL, 0, 1, NULL, 0},
    {"(*PRUNE:p)a", "a", 0, 1, 0, 0, 0, DL, NULL, 0, DL, NULL, 0, 1, "p", 0},
    {"(*MARK:mk)ab", "a", 0, 1, PCRE2_PARTIAL_SOFT, 0, 0, DL, NULL, 0, DL, NULL, 0,
     PCRE2_ERROR_PARTIAL, "mk", 0},
    /* Patterns of regular constructs, which the 8-bit linear engine
       answers with default options and a higher limit, and the pattern's
       own limit. */
    {"a", "a", 0, 1, 0, 0, 0, DL, NULL, 0, DL, NULL, 0, 1, NULL, 0},
    {"a|b", "a", 0, 1, 0, 0, 0, DL, NULL, 0, DL, NULL, 0, 1, NULL, 0},
    {"(a)+b", "ab", 0, 1, 0, 0, 0, DL, NULL, 0, DL, NULL, 0, 2, NULL, 0},
    {"(*LIMIT_DEPTH=0)(*MARK:mk)a", "a", UINT32_MAX, 1, 0, 0, 0, DL, NULL, 0, DL, NULL, 0, 1,
     "mk", 0},
    {"(*LIMIT_DEPTH=0)a", "a", UINT32_MAX, 1, 0, 0, 0, DL, NULL, 0, DL, NULL, 0, 1, NULL, 0},
    {"(*LIMIT_DEPTH=1)a", "a", UINT32_MAX, 1, 0, 0, 0, DL, NULL, 0, DL, NULL, 0, 1, NULL, 0},
    /* On the VM (ENDANCHORED), with or without a frame. Upstream's JIT
       does not take ENDANCHORED, so its interpreter answers. */
    {"a", "a", 0, 1, EA, 0, 0, DL, NULL, 0, DL, NULL, 0, DL, NULL, 0},
    {"(a)", "a", 0, 1, EA, 0, 0, DL, NULL, 0, DL, NULL, 0, DL, NULL, 0},
    {"a|b", "a", 0, 1, EA, 0, 0, DL, NULL, 0, DL, NULL, 0, DL, NULL, 0},
    {"(a)+b", "ab", 0, 1, EA, 0, 0, DL, NULL, 0, DL, NULL, 0, DL, NULL, 0},
    /* The match limit is checked first. */
    {"(*MARK:mk)a", "a", 0, 0, 0, 0, 0, ML, NULL, 0, ML, NULL, 0, 1, "mk", 0},
    {"a", "a", 0, 0, 0, 0, 0, ML, NULL, 0, ML, NULL, 0, 1, NULL, 0},
    /* Each of the two frames checks it: a match limit of 1 trips at the
       second frame, before a depth limit of 1, after a depth limit of 0.
       Upstream's JIT counts its own way and answers. */
    {"a", "a", 0, M1, EA, 0, 0, DL, NULL, 0, DL, NULL, 0, DL, NULL, 0},
    {"a", "a", 1, M1, EA, 0, 0, ML, NULL, 0, ML, NULL, 0, ML, NULL, 0},
    {"(*MARK:mk)a", "a", 1, M1, 0, 0, 0, ML, NULL, 0, ML, NULL, 0, 1, "mk", 0},
    /* No attempt: x is not in the subject. */
    {"(*MARK:mk)x", "a", 0, 1, 0, 0, 0, PCRE2_ERROR_NOMATCH, NULL, 0, PCRE2_ERROR_NOMATCH, NULL,
     0, PCRE2_ERROR_NOMATCH, NULL, 0},
    /* A callout is not called. */
    {"(?C1)a", "a", 0, 1, 0, 1, CO, DL, NULL, 0, DL, NULL, 0, CO, NULL, 1},
    {"(?C1)a", "a", 1, 1, 0, 1, CO, DL, NULL, 0, DL, NULL, 0, CO, NULL, 1},
    {"(?C1)a", "a", 0, 1, 0, 1, 0, DL, NULL, 0, DL, NULL, 0, 1, NULL, 1},
    {"(?C1)a", "a", 1, 1, 0, 1, 0, DL, NULL, 0, DL, NULL, 0, 1, NULL, 1},
    {"(?C1)(*MARK:mk)a", "a", 0, 1, 0, 1, 0, DL, NULL, 0, DL, NULL, 0, 1, "mk", 1},
    /* Limits of 1 and 2: 1 as 0; at 2 the counts differ (ABI-004). */
    {"(*MARK:mk)a", "a", 1, 1, 0, 0, 0, DL, NULL, 0, DL, NULL, 0, 1, "mk", 0},
    {"(*MARK:mk)a", "a", 2, 1, 0, 0, 0, 1, "mk", 0, DL, "mk", 0, 1, "mk", 0},
    {"(*MARK:mk)b|a", "a", 1, 1, 0, 0, 0, DL, NULL, 0, DL, NULL, 0, 1, NULL, 0},
    {"(*MARK:mk)b|a", "a", 2, 1, 0, 0, 0, 1, NULL, 0, DL, "mk", 0, 1, NULL, 0},
    {"a", "a", 1, 1, 0, 0, 0, DL, NULL, 0, DL, NULL, 0, 1, NULL, 0},
    {"a", "a", 2, 1, 0, 0, 0, 1, NULL, 0, 1, NULL, 0, 1, NULL, 0},
    {"a|b", "a", 1, 1, EA, 0, 0, DL, NULL, 0, DL, NULL, 0, DL, NULL, 0},
    {"(a)+b", "ab", 1, 1, EA, 0, 0, DL, NULL, 0, DL, NULL, 0, DL, NULL, 0},
};

#undef DL
#undef ML
#undef EA
#undef CO
#undef M1

#define NDROWS (sizeof drows / sizeof drows[0])

#ifdef UPSTREAM
#define DEPTH_RUNS 2
#define DEPTH_WANT(w, k, f) ((k) == 0 ? (w)->up_##f : (w)->jit_##f)
#else
#define DEPTH_RUNS 3
#define DEPTH_WANT(w, k, f) ((void)(k), (w)->want_##f)
#endif

/* The mark after an early error when another pattern set it: libpcre2 keeps
   it, cg-pcre2 gives NULL (docs/abi-changes.md, #1766). */
#ifdef UPSTREAM
#define OTHERS_MARK "old"
#else
#define OTHERS_MARK NULL
#endif

/* One width's run of the rows: W is 8, 16 or 32. */
#define DEFINE_WIDTH(W)                                                                   \
  static int cb_##W(pcre2_callout_block_##W *b, void *data) {                             \
    struct plan *p = data;                                                                \
    if (b->start_match < p->from) return 1;                                               \
    if (++p->calls < p->nth) return 0;                                                    \
    return p->rc;                                                                         \
  }                                                                                       \
  static void units_##W(PCRE2_UCHAR##W *out, const char *s) {                             \
    size_t i;                                                                             \
    for (i = 0; s[i] != 0; i++) out[i] = (PCRE2_UCHAR##W)(unsigned char)s[i];             \
    out[i] = 0;                                                                           \
  }                                                                                       \
  static int mark_is_##W(pcre2_match_data_##W *md, const char *want) {                    \
    PCRE2_SPTR##W m = pcre2_get_mark_##W(md);                                             \
    size_t i;                                                                             \
    if (want == NULL || m == NULL) return want == NULL && m == NULL;                      \
    for (i = 0; want[i] != 0; i++)                                                        \
      if (m[i] != (PCRE2_UCHAR##W)want[i]) return 0;                                      \
    return m[i] == 0 && m[-1] == (PCRE2_UCHAR##W)i;                                       \
  }                                                                                       \
  /* The earlier match that leaves a mark, "old", in the match data. */                   \
  static void prime_##W(pcre2_match_data_##W *md) {                                       \
    PCRE2_UCHAR##W p[16], s[2];                                                           \
    int e;                                                                                \
    PCRE2_SIZE eo;                                                                        \
    units_##W(p, "(*MARK:old)x");                                                         \
    units_##W(s, "x");                                                                    \
    pcre2_code_##W *re = pcre2_compile_##W(p, PCRE2_ZERO_TERMINATED, 0, &e, &eo, NULL);   \
    CHECK(re != NULL && pcre2_match_##W(re, s, 1, 0, 0, md, NULL) == 1 &&                 \
          mark_is_##W(md, "old"));                                                        \
    pcre2_code_free_##W(re);                                                              \
  }                                                                                       \
  static void run_##W(void) {                                                             \
    size_t r;                                                                             \
    for (r = 0; r < NROWS; r++) {                                                         \
      const struct row *w = &rows[r];                                                     \
      PCRE2_UCHAR##W p[64], s[16];                                                        \
      int e, rc, k;                                                                       \
      PCRE2_SIZE eo, len = strlen(w->subject);                                            \
      struct plan plan;                                                                   \
      units_##W(p, w->pattern);                                                           \
      units_##W(s, w->subject);                                                           \
      pcre2_code_##W *re =                                                                \
          pcre2_compile_##W(p, PCRE2_ZERO_TERMINATED, w->compile, &e, &eo, NULL);         \
      CHECK(re != NULL);                                                                  \
      if (re == NULL) continue;                                                           \
      pcre2_match_context_##W *mc = pcre2_match_context_create_##W(NULL);                 \
      pcre2_set_callout_##W(mc, cb_##W, &plan);                                           \
      pcre2_match_data_##W *md = pcre2_match_data_create_##W(4, NULL);                    \
      /* 0: the interpreter; 1: pcre2_match on JIT code; 2: pcre2_jit_match. */           \
      for (k = 0; k < 3; k++) {                                                           \
        if (k == 1 && pcre2_jit_compile_##W(re, PCRE2_JIT_COMPLETE | PCRE2_JIT_PARTIAL_SOFT | \
                                                    PCRE2_JIT_PARTIAL_HARD) != 0) {      \
          CHECK(!"pcre2_jit_compile");                                                    \
          break;                                                                          \
        }                                                                                 \
        prime_##W(md);                                                                    \
        plan.rc = w->rc;                                                                  \
        plan.from = w->from;                                                              \
        plan.nth = w->nth;                                                                \
        plan.calls = 0;                                                                   \
        rc = k < 2 ? pcre2_match_##W(re, s, len, 0, w->match, md, mc)                     \
                   : pcre2_jit_match_##W(re, s, len, 0, w->match, md, mc);                \
        printf("W%d row %zu (%s) %s: rc %d\n", W, r, w->pattern,                          \
               k == 0 ? "interp" : k == 1 ? "jit" : "jit_match", rc);                     \
        CHECK(rc == w->want_rc);                                                          \
        CHECK(mark_is_##W(md, w->want_mark));                                             \
      }                                                                                   \
      pcre2_match_data_free_##W(md);                                                      \
      pcre2_match_context_free_##W(mc);                                                   \
      pcre2_code_free_##W(re);                                                            \
    }                                                                                     \
  }                                                                                       \
  /* #1775: the depth rows (drows), on a match data whose mark "old" an                 \
     earlier match of another pattern set. */                                           \
  static void depth_##W(void) {                                                         \
    size_t r;                                                                           \
    int k;                                                                              \
    struct plan plan;                                                                   \
    for (r = 0; r < NDROWS; r++) {                                                      \
      const struct drow *w = &drows[r];                                                 \
      PCRE2_UCHAR##W p[64], s[16];                                                      \
      int e, rc;                                                                        \
      PCRE2_SIZE eo;                                                                    \
      units_##W(p, w->pattern);                                                         \
      units_##W(s, w->subject);                                                         \
      pcre2_code_##W *re = pcre2_compile_##W(p, PCRE2_ZERO_TERMINATED, 0, &e, &eo, NULL); \
      CHECK(re != NULL);                                                                \
      if (re == NULL) continue;                                                         \
      pcre2_match_context_##W *mc = pcre2_match_context_create_##W(NULL);               \
      pcre2_match_data_##W *md = pcre2_match_data_create_##W(4, NULL);                  \
      if (w->depth != UINT32_MAX) pcre2_set_depth_limit_##W(mc, w->depth);              \
      if (w->match != 1) pcre2_set_match_limit_##W(mc, w->match == 0 ? 0 : 1);         \
      if (w->hook) pcre2_set_callout_##W(mc, cb_##W, &plan);                            \
      for (k = 0; k < DEPTH_RUNS; k++) {                                                \
        if (k == 1 && pcre2_jit_compile_##W(re, PCRE2_JIT_COMPLETE | PCRE2_JIT_PARTIAL_SOFT) != 0) { \
          CHECK(!"pcre2_jit_compile");                                                  \
          break;                                                                        \
        }                                                                               \
        if (k == 2 && (w->options & PCRE2_ENDANCHORED) != 0) break;                     \
        prime_##W(md);                                                                  \
        plan.rc = w->hook_rc;                                                           \
        plan.from = 0;                                                                  \
        plan.nth = 1;                                                                   \
        plan.calls = 0;                                                                 \
        rc = k < 2 ? pcre2_match_##W(re, s, strlen(w->subject), 0, w->options, md, mc)  \
                   : pcre2_jit_match_##W(re, s, strlen(w->subject), 0, w->options, md, mc); \
        printf("W%d depth row %zu (%s, depth %u, options %#x) %s: rc %d, calls %d\n", W, \
               r, w->pattern, (unsigned)w->depth, (unsigned)w->options,                 \
               k == 0 ? "interp" : k == 1 ? "jit" : "jit_match", rc, plan.calls);       \
        CHECK(rc == DEPTH_WANT(w, k, rc));                                              \
        CHECK(mark_is_##W(md, DEPTH_WANT(w, k, mark)));                                 \
        CHECK(plan.calls == DEPTH_WANT(w, k, calls));                                   \
      }                                                                                 \
      pcre2_match_data_free_##W(md);                                                    \
      pcre2_match_context_free_##W(mc);                                                 \
      pcre2_code_free_##W(re);                                                          \
    }                                                                                   \
  }                                                                                     \
  /* #1766: an error before the first attempt leaves the earlier call's mark.            \
     bad/nbad is an invalid UTF subject at this width; utfoff, if nonzero, a           \
     start inside a character of the two-unit subject two[]. The mark is primed        \
     by re itself (same) or by old, another pattern (OTHERS_MARK). nat has no         \
     verbs, so an earlier mark is always another pattern's there; at 8 bits its      \
     UTF error after pcre2_jit_compile comes from its native code (try_native):       \
     the long call tiers it up and the next calls make its code. "^a" would not      \
     do: the entry leaves an ASCII-only pattern, and a search for group 0 alone,       \
     to the matcher. */                                                                \
  static void early_##W(const uint32_t *bad, size_t nbad, int bad_rc, const uint32_t *two, \
                        size_t utfoff) {                                                  \
    PCRE2_UCHAR##W p[32], po[16], pn[16], so[2], s[8], a[2], lng[300];                   \
    int e, k, c, same, rc;                                                                \
    PCRE2_SIZE eo;                                                                        \
    size_t i;                                                                             \
    units_##W(p, "(*MARK:old)x|(*MARK:mk)a");                                             \
    units_##W(po, "(*MARK:old)x");                                                        \
    units_##W(pn, "^(a)(.)");                                                             \
    units_##W(so, "x");                                                                   \
    units_##W(a, "a");                                                                    \
    pcre2_code_##W *old = pcre2_compile_##W(po, PCRE2_ZERO_TERMINATED, 0, &e, &eo, NULL); \
    pcre2_code_##W *re = pcre2_compile_##W(p, PCRE2_ZERO_TERMINATED, PCRE2_UTF, &e, &eo, NULL); \
    pcre2_code_##W *nat = pcre2_compile_##W(pn, PCRE2_ZERO_TERMINATED, PCRE2_UTF, &e, &eo, NULL); \
    pcre2_match_data_##W *md = pcre2_match_data_create_##W(4, NULL);                      \
    CHECK(old != NULL && re != NULL && nat != NULL && md != NULL);                        \
    if (old == NULL || re == NULL || nat == NULL || md == NULL) return;                   \
    /* 0: the interpreter; 1: pcre2_match on JIT code. */                                 \
    for (k = 0; k < 2; k++) {                                                             \
      if (k == 1 && (pcre2_jit_compile_##W(re, PCRE2_JIT_COMPLETE) != 0 ||                \
                     pcre2_jit_compile_##W(nat, PCRE2_JIT_COMPLETE) != 0)) {              \
        CHECK(!"pcre2_jit_compile");                                                      \
        break;                                                                            \
      }                                                                                   \
      for (same = 1; same >= 0; same--)                                                   \
        for (c = 0; c < 5; c++) {                                                         \
          pcre2_match_context_##W *mc = pcre2_match_context_create_##W(NULL);             \
          int want = c == 0 ? bad_rc : c == 1 ? PCRE2_ERROR_BADUTFOFFSET                  \
                   : c == 2 ? PCRE2_ERROR_BADOFFSETLIMIT                                  \
                   : c == 3 ? PCRE2_ERROR_HEAPLIMIT : PCRE2_ERROR_BADOPTION;              \
          if (c == 1 && utfoff == 0) {                                                    \
            pcre2_match_context_free_##W(mc);                                             \
            continue;                                                                     \
          }                                                                               \
          /* JIT code has no heap frames: pcre2_match runs it. */                         \
          if (c == 3 && k == 1) {                                                         \
            pcre2_match_context_free_##W(mc);                                             \
            continue;                                                                     \
          }                                                                               \
          CHECK(pcre2_match_##W(same ? re : old, so, 1, 0, 0, md, NULL) == 1 &&           \
                mark_is_##W(md, "old"));                                                  \
          if (c == 0) {                                                                   \
            for (i = 0; i < nbad; i++) s[i] = (PCRE2_UCHAR##W)bad[i];                     \
            rc = pcre2_match_##W(re, s, nbad, 0, 0, md, mc);                              \
          } else if (c == 1) {                                                            \
            for (i = 0; i < 2; i++) s[i] = (PCRE2_UCHAR##W)two[i];                        \
            rc = pcre2_match_##W(re, s, 2, utfoff, 0, md, mc);                            \
          } else if (c == 4) {                                                            \
            /* Partial matching with PCRE2_ENDANCHORED. */                                \
            rc = pcre2_match_##W(re, a, 1, 0, PCRE2_PARTIAL_SOFT | PCRE2_ENDANCHORED, md, \
                                 mc);                                                     \
          } else {                                                                        \
            if (c == 2) pcre2_set_offset_limit_##W(mc, 0);                                \
            if (c == 3) pcre2_set_heap_limit_##W(mc, 0);                                  \
            rc = pcre2_match_##W(re, a, 1, 0, 0, md, mc);                                 \
          }                                                                               \
          printf("W%d early %d (%s, %s): rc %d\n", W, c, k == 0 ? "interp" : "jit",       \
                 same ? "same" : "other", rc);                                            \
          CHECK(rc == want);                                                              \
          CHECK(mark_is_##W(md, same ? "old" : OTHERS_MARK));                             \
          pcre2_match_context_free_##W(mc);                                               \
        }                                                                                 \
      /* The native route (8 bits, k 1): a UTF error from nat's code. */                  \
      for (i = 0; i < sizeof lng / sizeof lng[0]; i++) lng[i] = a[0];                     \
      for (i = 0; i < 16; i++)                                                            \
        CHECK(pcre2_match_##W(nat, lng, sizeof lng / sizeof lng[0], 0, 0, md, NULL) == 3); \
      CHECK(pcre2_match_##W(old, so, 1, 0, 0, md, NULL) == 1 && mark_is_##W(md, "old"));  \
      s[0] = a[0];                                                                        \
      for (i = 0; i < nbad; i++) s[i + 1] = (PCRE2_UCHAR##W)bad[i];                       \
      rc = pcre2_match_##W(nat, s, nbad + 1, 0, 0, md, NULL);                             \
      printf("W%d early nat (%s): rc %d\n", W, k == 0 ? "interp" : "jit", rc);            \
      CHECK(rc == bad_rc);                                                                \
      CHECK(mark_is_##W(md, OTHERS_MARK));                                                \
    }                                                                                     \
    pcre2_match_data_free_##W(md);                                                        \
    pcre2_code_free_##W(nat);                                                             \
    pcre2_code_free_##W(re);                                                              \
    pcre2_code_free_##W(old);                                                             \
  }                                                                                       \
  /* #1770: pcre2_dfa_match's errors before its first attempt leave the earlier          \
     call's mark as pcre2_match's do (same pattern: "old"; another: OTHERS_MARK).        \
     After the first attempt it is NULL: a callout's return of the same codes, no      \
     match, an unsupported item. iv is re with PCRE2_MATCH_INVALID_UTF; cl's first     \
     branch fails at x before its mark, so the DFA reaches only (?C1). The early       \
     rows run again with a callout set on the context (hook), which re never calls:    \
     a callout set does not make a call one after the first attempt (#1811). */        \
  static void dfa_##W(const uint32_t *bad, size_t nbad, int bad_rc, const uint32_t *two,  \
                      size_t utfoff) {                                                    \
    static const int late[] = {0, PCRE2_ERROR_BADUTFOFFSET, PCRE2_ERROR_BADOFFSETLIMIT,   \
                               PCRE2_ERROR_BADOPTION, PCRE2_ERROR_DFA_BADRESTART,         \
                               PCRE2_ERROR_DFA_UINVALID_UTF};                             \
    PCRE2_UCHAR##W p[32], po[16], pl[32], so[2], s[8], a[2], b[2];                        \
    int e, c, same, hook, rc, want, ws[64];                                               \
    PCRE2_SIZE eo;                                                                        \
    size_t i;                                                                             \
    struct plan plan;                                                                     \
    units_##W(p, "(*MARK:old)x|(*MARK:mk)a");                                           \
    units_##W(po, "(*MARK:old)x");                                                        \
    units_##W(pl, "x(*MARK:old)|(?C1)a");                                                 \
    units_##W(so, "x");                                                                   \
    units_##W(a, "a");                                                                    \
    units_##W(b, "b");                                                                    \
    pcre2_code_##W *old = pcre2_compile_##W(po, PCRE2_ZERO_TERMINATED, 0, &e, &eo, NULL); \
    pcre2_code_##W *re = pcre2_compile_##W(p, PCRE2_ZERO_TERMINATED, PCRE2_UTF, &e, &eo, NULL); \
    pcre2_code_##W *iv = pcre2_compile_##W(p, PCRE2_ZERO_TERMINATED,                      \
                                           PCRE2_UTF | PCRE2_MATCH_INVALID_UTF, &e, &eo, NULL); \
    pcre2_code_##W *cl = pcre2_compile_##W(pl, PCRE2_ZERO_TERMINATED, PCRE2_UTF, &e, &eo, NULL); \
    pcre2_match_data_##W *md = pcre2_match_data_create_##W(4, NULL);                      \
    CHECK(old != NULL && re != NULL && iv != NULL && cl != NULL && md != NULL);           \
    if (old == NULL || re == NULL || iv == NULL || cl == NULL || md == NULL) return;      \
    for (hook = 0; hook < 2; hook++)                                                      \
    for (same = 1; same >= 0; same--)                                                     \
      for (c = 0; c < 8; c++) {                                                           \
        pcre2_match_context_##W *mc = pcre2_match_context_create_##W(NULL);               \
        pcre2_code_##W *code = c == 5 ? iv : re;                                          \
        plan.rc = 0;                                                                      \
        plan.from = 0;                                                                    \
        plan.nth = 1;                                                                     \
        plan.calls = 0;                                                                   \
        if (hook) pcre2_set_callout_##W(mc, cb_##W, &plan);                               \
        PCRE2_UCHAR##W *subj = a;                                                         \
        PCRE2_SIZE len = 1, start = 0, wscount = 64;                                      \
        uint32_t opts = 0;                                                                \
        want = c == 0 ? bad_rc : late[c < 6 ? c : 0];                                     \
        if (c == 1 && utfoff == 0) {                                                      \
          pcre2_match_context_free_##W(mc);                                               \
          continue;                                                                       \
        }                                                                                 \
        if (c == 0) {                                                                     \
          for (i = 0; i < nbad; i++) s[i] = (PCRE2_UCHAR##W)bad[i];                       \
          subj = s;                                                                       \
          len = nbad;                                                                     \
        } else if (c == 1) {                                                              \
          for (i = 0; i < 2; i++) s[i] = (PCRE2_UCHAR##W)two[i];                          \
          subj = s;                                                                       \
          len = 2;                                                                        \
          start = utfoff;                                                                 \
        } else if (c == 2) {                                                              \
          pcre2_set_offset_limit_##W(mc, 0);                                              \
        } else if (c == 3) {                                                              \
          opts = PCRE2_PARTIAL_SOFT | PCRE2_ENDANCHORED;                                  \
        } else if (c == 4) {                                                              \
          opts = PCRE2_DFA_RESTART; /* no earlier partial match */                        \
        } else if (c == 6) {                                                              \
          wscount = 19;                                                                   \
          want = PCRE2_ERROR_DFA_WSSIZE;                                                  \
        } else if (c == 7) {                                                              \
          start = 2;                                                                      \
          want = PCRE2_ERROR_BADOFFSET;                                                   \
        }                                                                                 \
        CHECK(pcre2_match_##W(same ? code : old, so, 1, 0, 0, md, NULL) == 1 &&           \
              mark_is_##W(md, "old"));                                                    \
        memset(ws, 0, sizeof ws);                                                         \
        rc = pcre2_dfa_match_##W(code, subj, len, start, opts, md, mc, ws, wscount);      \
        printf("W%d dfa early %d (%s%s): rc %d\n", W, c, same ? "same" : "other",        \
               hook ? ", callout set" : "", rc);                                          \
        CHECK(rc == want && plan.calls == 0);                                             \
        /* The workspace size and the start offset are argument checks, which leave      \
           the match data's pattern too, so its mark stays on both libraries. */         \
        CHECK(mark_is_##W(md, same || c >= 6 ? "old" : OTHERS_MARK));                     \
        pcre2_match_context_free_##W(mc);                                                 \
      }                                                                                   \
    /* After the first attempt: a callout's return of each early code. */                 \
    for (c = 0; c < 6; c++) {                                                             \
      pcre2_match_context_##W *mc = pcre2_match_context_create_##W(NULL);                 \
      want = c == 0 ? bad_rc : late[c];                                                   \
      pcre2_set_callout_##W(mc, cb_##W, &plan);                                           \
      plan.rc = want;                                                                     \
      plan.from = 0;                                                                      \
      plan.nth = 1;                                                                       \
      plan.calls = 0;                                                                     \
      CHECK(pcre2_match_##W(cl, so, 1, 0, 0, md, NULL) == 1 && mark_is_##W(md, "old"));   \
      rc = pcre2_dfa_match_##W(cl, a, 1, 0, 0, md, mc, ws, 64);                           \
      printf("W%d dfa callout %d: rc %d\n", W, c, rc);                                    \
      CHECK(rc == want && plan.calls == 1);                                               \
      CHECK(mark_is_##W(md, NULL));                                                       \
      pcre2_match_context_free_##W(mc);                                                   \
    }                                                                                     \
    /* No match, and an item the DFA cannot run. */                                       \
    CHECK(pcre2_match_##W(cl, so, 1, 0, 0, md, NULL) == 1 && mark_is_##W(md, "old"));     \
    rc = pcre2_dfa_match_##W(cl, b, 1, 0, 0, md, NULL, ws, 64);                           \
    printf("W%d dfa nomatch: rc %d\n", W, rc);                                            \
    CHECK(rc == PCRE2_ERROR_NOMATCH && mark_is_##W(md, NULL));                            \
    CHECK(pcre2_match_##W(re, so, 1, 0, 0, md, NULL) == 1 && mark_is_##W(md, "old"));     \
    rc = pcre2_dfa_match_##W(re, a, 1, 0, 0, md, NULL, ws, 64);                           \
    printf("W%d dfa uitem: rc %d\n", W, rc);                                              \
    CHECK(rc == PCRE2_ERROR_DFA_UITEM && mark_is_##W(md, NULL));                          \
    pcre2_match_data_free_##W(md);                                                        \
    pcre2_code_free_##W(cl);                                                              \
    pcre2_code_free_##W(iv);                                                              \
    pcre2_code_free_##W(re);                                                              \
    pcre2_code_free_##W(old);                                                             \
  }

DEFINE_WIDTH(8)
DEFINE_WIDTH(16)
DEFINE_WIDTH(32)

/* #2498: match limits of 0, 1 and 2 (ABI-051). libpcre2 10.49's
   interpreter counts the match limit afresh at each attempt, a call per
   frame, and its attempt makes two frames (its first and the pattern's
   outer group's) before the first item, so a limit of 1 trips at every
   attempt, before any item or callout. cg-pcre2 charges the attempt one
   call, then a call per backtracking frame pushed, capture group entered
   and loop iteration's jump back that pushed no frame (ABI-004): under a
   limit of 1 an attempt that charges nothing more answers. Each row runs
   through pcre2_match before JIT compilation; `want` is cg-pcre2's
   answer, `up` (under -DUPSTREAM) libpcre2's. `calls` counts the callout
   function's calls, which return 0. */
struct mrow {
  const char *pattern;
  const char *subject;
  uint32_t limit; /* UINT32_MAX leaves the context's limit unset */
  uint32_t options;
  int wide; /* 1: a row for the VM at 16 and 32 bits only (the 8-bit
               library's linear engine takes it with these options,
               ABI-013) */
  int want_rc, want_calls;
  int up_rc, up_calls;
};

#define ML PCRE2_ERROR_MATCHLIMIT
#define EA PCRE2_ENDANCHORED

static const struct mrow mrows[] = {
    /* A limit of 1: an attempt that pushes no frame, enters no capture
       group and jumps back for no iteration answers on cg-pcre2. */
    {"a", "a", 1, 0, 1, 1, 0, ML, 0},
    {"a", "a", 1, EA, 0, 1, 0, ML, 0},
    {"abc", "ab", 1, PCRE2_PARTIAL_HARD, 0, PCRE2_ERROR_PARTIAL, 0, ML, 0},
    {"ab", "aab", 1, EA, 0, 1, 0, ML, 0},
    {"a(?C1)b", "ab", 1, EA, 0, 1, 1, ML, 0},
    {"(*LIMIT_MATCH=1)a", "a", UINT32_MAX, EA, 0, 1, 0, ML, 0},
    /* A branch point, a group repeat, a capture group's entry and a
       loop's jump back each cost a call, so these trip as upstream. */
    {"a|b", "a", 1, 0, 1, ML, 0, ML, 0},
    {"a|b", "a", 1, EA, 0, ML, 0, ML, 0},
    {"(a)+b", "ab", 1, 0, 1, ML, 0, ML, 0},
    {"(a)+b", "ab", 1, EA, 0, ML, 0, ML, 0},
    {"(a)", "a", 1, EA, 0, ML, 0, ML, 0},
    {"(?:ab)+", "abab", 1, EA, 0, ML, 0, ML, 0},
    /* A limit of 0 trips at the first attempt; no attempt, no match. */
    {"a", "a", 0, EA, 0, ML, 0, ML, 0},
    {"x", "a", 0, 0, 0, PCRE2_ERROR_NOMATCH, 0, PCRE2_ERROR_NOMATCH, 0},
    /* Limits of 2 and 3: ABI-004's counts. */
    {"a", "a", 2, EA, 0, 1, 0, 1, 0},
    {"(a)", "a", 2, EA, 0, 2, 0, ML, 0},
    {"(a)", "a", 3, EA, 0, 2, 0, 2, 0},
};

#undef ML
#undef EA

#define NMROWS (sizeof mrows / sizeof mrows[0])

#ifdef UPSTREAM
#define MLIMIT_WANT(w, f) ((w)->up_##f)
#define MLIMIT_SKIP(w, width) 0
#else
#define MLIMIT_WANT(w, f) ((w)->want_##f)
#define MLIMIT_SKIP(w, width) ((w)->wide && (width) == 8)
#endif

#define DEFINE_MLIMIT(W)                                                                  \
  static void mlimit_##W(void) {                                                          \
    size_t r;                                                                             \
    struct plan plan;                                                                     \
    for (r = 0; r < NMROWS; r++) {                                                        \
      const struct mrow *w = &mrows[r];                                                   \
      PCRE2_UCHAR##W p[64], s[16];                                                        \
      int e, rc;                                                                          \
      PCRE2_SIZE eo;                                                                      \
      if (MLIMIT_SKIP(w, W)) continue;                                                    \
      units_##W(p, w->pattern);                                                           \
      units_##W(s, w->subject);                                                           \
      pcre2_code_##W *re = pcre2_compile_##W(p, PCRE2_ZERO_TERMINATED, 0, &e, &eo, NULL); \
      CHECK(re != NULL);                                                                  \
      if (re == NULL) continue;                                                           \
      pcre2_match_context_##W *mc = pcre2_match_context_create_##W(NULL);                 \
      pcre2_match_data_##W *md = pcre2_match_data_create_##W(4, NULL);                    \
      if (w->limit != UINT32_MAX) pcre2_set_match_limit_##W(mc, w->limit);                \
      pcre2_set_callout_##W(mc, cb_##W, &plan);                                           \
      plan.rc = 0;                                                                        \
      plan.from = 0;                                                                      \
      plan.nth = 1;                                                                       \
      plan.calls = 0;                                                                     \
      rc = pcre2_match_##W(re, s, strlen(w->subject), 0, w->options, md, mc);             \
      printf("W%d match limit row %zu (%s, limit %u, options %#x): rc %d, calls %d\n", W, \
             r, w->pattern, (unsigned)w->limit, (unsigned)w->options, rc, plan.calls);    \
      CHECK(rc == MLIMIT_WANT(w, rc));                                                    \
      CHECK(plan.calls == MLIMIT_WANT(w, calls));                                         \
      pcre2_match_data_free_##W(md);                                                      \
      pcre2_match_context_free_##W(mc);                                                   \
      pcre2_code_free_##W(re);                                                            \
    }                                                                                     \
  }

DEFINE_MLIMIT(8)
DEFINE_MLIMIT(16)
DEFINE_MLIMIT(32)

int main(void) {
  run_8();
  run_16();
  run_32();
  depth_8();
  depth_16();
  depth_32();
  mlimit_8();
  mlimit_16();
  mlimit_32();
  {
    static const uint32_t bad8[] = {0xc3, 0x41}, two8[] = {0xc3, 0xa9};
    static const uint32_t bad16[] = {0xdc00}, two16[] = {0xd83d, 0xde00};
    static const uint32_t bad32[] = {0x110000};
    early_8(bad8, 2, PCRE2_ERROR_UTF8_ERR6, two8, 1);
    early_8(two8, 1, PCRE2_ERROR_UTF8_ERR1, two8, 1);
    early_16(bad16, 1, PCRE2_ERROR_UTF16_ERR3, two16, 1);
    early_32(bad32, 1, PCRE2_ERROR_UTF32_ERR2, two16, 0);
    dfa_8(bad8, 2, PCRE2_ERROR_UTF8_ERR6, two8, 1);
    dfa_8(two8, 1, PCRE2_ERROR_UTF8_ERR1, two8, 1);
    dfa_16(bad16, 1, PCRE2_ERROR_UTF16_ERR3, two16, 1);
    dfa_32(bad32, 1, PCRE2_ERROR_UTF32_ERR2, two16, 0);
  }
  return report();
}
