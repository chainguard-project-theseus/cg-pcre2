/* tests/abi/jit.c: the JIT emulation through include/pcre2.h (ci/abi.sh,
design 4.7). haproxy's and PHP's call sequences (compile, jit_compile,
jit_match) must give the matches pcre2_match gives, and the argument checks
must return upstream's codes. Every check prints a line; the exit status is
the number of failures. */

#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "check.h"

static pcre2_code *compile(const char *pattern, uint32_t options) {
  int err;
  PCRE2_SIZE off;
  return pcre2_compile((PCRE2_SPTR)pattern, PCRE2_ZERO_TERMINATED, options,
                       &err, &off, NULL);
}

/* Enough pcre2_jit_match calls on the ASCII subject s that a pattern's
   native code is made (docs/jit.md 3.7): its fast tier's budget (about
   2500 units of work), then the make gate's (vm::bt::MAKE_WORK, 500,
   #2347), a call counting 6 and one a unit of the subject. Each call
   answers as pcre2_match. */
static void warm(pcre2_code *re, pcre2_match_data *md, const char *s) {
  size_t len = strlen(s);
  for (int i = 0; i < 1200; i++) {
    int vm = pcre2_match(re, (PCRE2_SPTR)s, len, 0, PCRE2_NO_JIT, md, NULL);
    CHECK(pcre2_jit_match(re, (PCRE2_SPTR)s, len, 0, 0, md, NULL) == vm);
  }
}

/* JIT is reported available, with the target string of this architecture. */
static void config(void) {
  uint32_t jit = 0;
  char target[64];
  CHECK(pcre2_config(PCRE2_CONFIG_JIT, &jit) == 0 && jit == 1);
  CHECK(pcre2_config(PCRE2_CONFIG_JITTARGET, target) > 0 &&
        strcmp(target, CG_PCRE2_JITTARGET) == 0);
}

/* haproxy (src/regex.c): any jit_compile error other than JIT_BADOPTION is
   fatal; on 0 it calls pcre2_jit_match through a function pointer, with
   match data from the pattern and no match context. */
typedef int (*match_fn)(const pcre2_code *, PCRE2_SPTR, PCRE2_SIZE, PCRE2_SIZE,
                        uint32_t, pcre2_match_data *, pcre2_match_context *);

static void haproxy(void) {
  pcre2_code *re = compile("^/api/(v[0-9]+)/([a-z]+)", PCRE2_CASELESS);
  CHECK(re != NULL);
  int jit = pcre2_jit_compile(re, PCRE2_JIT_COMPLETE);
  CHECK(jit == 0);
  match_fn mfn = jit == 0 ? pcre2_jit_match : pcre2_match;
  CHECK(mfn == pcre2_jit_match);

  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  CHECK(md != NULL && pcre2_get_ovector_count(md) == 3);
  const char *subj = "/API/v2/Users/7";
  int rc = mfn(re, (PCRE2_SPTR)subj, strlen(subj), 0, 0, md, NULL);
  PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
  CHECK(rc == 3);
  CHECK(ov[0] == 0 && ov[1] == 13 && ov[2] == 5 && ov[3] == 7 &&
        ov[4] == 8 && ov[5] == 13);
  subj = "/static/x";
  CHECK(mfn(re, (PCRE2_SPTR)subj, strlen(subj), 0, 0, md, NULL) ==
        PCRE2_ERROR_NOMATCH);
  /* NOTBOL is honoured by the fast path. */
  subj = "/api/v1/a";
  CHECK(mfn(re, (PCRE2_SPTR)subj, strlen(subj), 0, PCRE2_NOTBOL, md, NULL) ==
        PCRE2_ERROR_NOMATCH);
  CHECK(mfn(re, (PCRE2_SPTR)subj, strlen(subj), 0, 0, md, NULL) == 3);
  pcre2_match_data_free(md);
  pcre2_code_free(re);
}

/* PHP (ext/pcre/php_pcre.c): a general context, a JIT stack assigned to
   the match context, jit_compile(COMPLETE), then preg_match_all's loop of
   pcre2_jit_match calls with PCRE2_NO_UTF_CHECK, each compared with
   pcre2_match on the same arguments. */
static void php(void) {
  pcre2_general_context *gctx = pcre2_general_context_create(NULL, NULL, NULL);
  CHECK(gctx != NULL);
  pcre2_compile_context *cctx = pcre2_compile_context_create(gctx);
  pcre2_match_context *mctx = pcre2_match_context_create(gctx);
  pcre2_jit_stack *jit_stack =
      pcre2_jit_stack_create(32 * 1024, 192 * 1024, gctx);
  CHECK(cctx != NULL && mctx != NULL && jit_stack != NULL);
  pcre2_jit_stack_assign(mctx, NULL, jit_stack);

  int err;
  PCRE2_SIZE off;
  pcre2_code *re = pcre2_compile((PCRE2_SPTR) "(\\w+)=(\\d*)",
                                 PCRE2_ZERO_TERMINATED, PCRE2_UTF, &err, &off,
                                 cctx);
  CHECK(re != NULL);
  CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE) == 0);

  pcre2_match_data *md = pcre2_match_data_create(32, gctx);
  pcre2_match_data *md2 = pcre2_match_data_create(32, gctx);
  const char *subj = "a=1, bb=, ccc=333 d";
  PCRE2_SIZE len = strlen(subj), start = 0;
  static const PCRE2_SIZE want[][6] = {
      {0, 3, 0, 1, 2, 3}, {5, 8, 5, 7, 8, 8}, {10, 17, 10, 13, 14, 17}};
  int n = 0;
  for (;;) {
    int rc = pcre2_jit_match(re, (PCRE2_SPTR)subj, len, start,
                             PCRE2_NO_UTF_CHECK, md, mctx);
    int rc2 = pcre2_match(re, (PCRE2_SPTR)subj, len, start,
                          PCRE2_NO_UTF_CHECK, md2, mctx);
    CHECK(rc == rc2);
    if (rc < 0) {
      CHECK(rc == PCRE2_ERROR_NOMATCH);
      break;
    }
    PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
    PCRE2_SIZE *ov2 = pcre2_get_ovector_pointer(md2);
    CHECK(rc == 3 && memcmp(ov, ov2, 6 * sizeof *ov) == 0);
    CHECK(n < 3 && memcmp(ov, want[n], sizeof want[n]) == 0);
    n++;
    start = ov[1];
    if (n > 3) break;
  }
  CHECK(n == 3);

  pcre2_match_data_free(md2);
  pcre2_match_data_free(md);
  pcre2_code_free(re);
  pcre2_jit_stack_free(jit_stack);
  pcre2_match_context_free(mctx);
  pcre2_compile_context_free(cctx);
  pcre2_general_context_free(gctx);
}

/* The modes jit_compile records gate jit_match, as upstream. */
static void modes(void) {
  pcre2_code *re = compile("abc", 0);
  pcre2_match_data *md = pcre2_match_data_create(2, NULL);
  PCRE2_SPTR s = (PCRE2_SPTR) "xabcx";

  /* Not JIT-compiled yet: JIT_BADOPTION, and pcre2_match still works. */
  CHECK(pcre2_jit_match(re, s, 5, 0, 0, md, NULL) == PCRE2_ERROR_JIT_BADOPTION);
  CHECK(pcre2_match(re, s, 5, 0, 0, md, NULL) == 1);
  /* Options 0 compiles no mode. */
  CHECK(pcre2_jit_compile(re, 0) == 0);
  CHECK(pcre2_jit_match(re, s, 5, 0, 0, md, NULL) == PCRE2_ERROR_JIT_BADOPTION);

  CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE) == 0);
  CHECK(pcre2_jit_match(re, s, 5, 0, 0, md, NULL) == 1);
  CHECK(pcre2_jit_match(re, s, 5, 0, PCRE2_PARTIAL_SOFT, md, NULL) ==
        PCRE2_ERROR_JIT_BADOPTION);
  CHECK(pcre2_jit_match(re, s, 5, 0, PCRE2_PARTIAL_HARD, md, NULL) ==
        PCRE2_ERROR_JIT_BADOPTION);
  /* Once compiled, partial modes give what pcre2_match gives. */
  CHECK(pcre2_jit_compile(re, PCRE2_JIT_PARTIAL_SOFT | PCRE2_JIT_PARTIAL_HARD) ==
        0);
  CHECK(pcre2_jit_match(re, s, 3, 0, PCRE2_PARTIAL_HARD, md, NULL) ==
        pcre2_match(re, s, 3, 0, PCRE2_PARTIAL_HARD, md, NULL));
  CHECK(pcre2_jit_match(re, s, 3, 0, PCRE2_PARTIAL_SOFT, md, NULL) ==
        pcre2_match(re, s, 3, 0, PCRE2_PARTIAL_SOFT, md, NULL));
  /* Bits the JIT does not support are ignored: ANCHORED does not anchor. */
  CHECK(pcre2_jit_match(re, s, 5, 0, PCRE2_ANCHORED, md, NULL) == 1);
  CHECK(pcre2_match(re, s, 5, 0, PCRE2_ANCHORED, md, NULL) ==
        PCRE2_ERROR_NOMATCH);

  /* A copy is not JIT-compiled, as upstream. */
  pcre2_code *copy = pcre2_code_copy(re);
  CHECK(pcre2_jit_match(copy, s, 5, 0, 0, md, NULL) ==
        PCRE2_ERROR_JIT_BADOPTION);
  pcre2_code_free(copy);
  pcre2_match_data_free(md);
  pcre2_code_free(re);
}

/* Negative: upstream's codes for bad option bits and NULL arguments. */
static void negative(void) {
  pcre2_code *re = compile("a", 0);
  pcre2_match_data *md = pcre2_match_data_create(2, NULL);
  PCRE2_SPTR s = (PCRE2_SPTR) "a";

  CHECK(pcre2_jit_compile(re, 0x8) == PCRE2_ERROR_JIT_BADOPTION);
  CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE | 0x10000) ==
        PCRE2_ERROR_JIT_BADOPTION);
  CHECK(pcre2_jit_compile(re, 0xffffffffu) == PCRE2_ERROR_JIT_BADOPTION);
  CHECK(pcre2_jit_compile(re, PCRE2_JIT_TEST_ALLOC | PCRE2_JIT_COMPLETE) ==
        PCRE2_ERROR_JIT_BADOPTION);
  /* None of those recorded a mode. */
  CHECK(pcre2_jit_match(re, s, 1, 0, 0, md, NULL) == PCRE2_ERROR_JIT_BADOPTION);
  /* lighttpd's probe: TEST_ALLOC alone ignores the code, even NULL. */
  CHECK(pcre2_jit_compile(NULL, PCRE2_JIT_TEST_ALLOC) == 0);
  CHECK(pcre2_jit_compile(NULL, PCRE2_JIT_COMPLETE) == PCRE2_ERROR_NULL);
  /* JIT_INVALID_UTF after a mode compiled without it. */
  CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE) == 0);
  CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE | PCRE2_JIT_INVALID_UTF) ==
        PCRE2_ERROR_JIT_BADOPTION);

  /* jit_match with NULL match data or code: pcre2_match's PCRE2_ERROR_NULL
     (upstream's fast path would crash). */
  CHECK(pcre2_jit_match(re, s, 1, 0, 0, NULL, NULL) == PCRE2_ERROR_NULL);
  CHECK(pcre2_jit_match(NULL, s, 1, 0, 0, md, NULL) == PCRE2_ERROR_NULL);
  CHECK(pcre2_jit_match(re, NULL, 1, 0, 0, md, NULL) == PCRE2_ERROR_NULL);
  CHECK(pcre2_jit_match(re, s, 1, 2, 0, md, NULL) == PCRE2_ERROR_BADOFFSET);

  /* JIT stacks: sizes upstream refuses give NULL; NULL frees are fine. */
  CHECK(pcre2_jit_stack_create(0, 1024, NULL) == NULL);
  CHECK(pcre2_jit_stack_create(1024, 0, NULL) == NULL);
  CHECK(pcre2_jit_stack_create(1, SIZE_MAX, NULL) == NULL);
  pcre2_jit_stack_free(NULL);
  pcre2_jit_stack_assign(NULL, NULL, NULL);
  pcre2_jit_free_unused_memory(NULL);

  pcre2_match_data_free(md);
  pcre2_code_free(re);
}

/* Where libpcre2's JIT and its interpreter disagree, jit_match gives the
   interpreter's result (ABI-008). libpcre2 10.49's JIT misses this soft
   partial match with MATCH_INVALID_UTF, which its interpreter reports at
   2..6 (#287). */
static void interpreter_result(void) {
  pcre2_code *re = compile("(.)*Ac", PCRE2_UTF | PCRE2_MATCH_INVALID_UTF |
                                         PCRE2_CASELESS | PCRE2_UNGREEDY |
                                         PCRE2_FIRSTLINE);
  CHECK(re != NULL);
  CHECK(pcre2_jit_compile(re, PCRE2_JIT_PARTIAL_SOFT) == 0);
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  PCRE2_SPTR s = (PCRE2_SPTR) "\n\xd7\0 cc";
  PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
  CHECK(pcre2_match(re, s, 6, 0, PCRE2_PARTIAL_SOFT | PCRE2_NO_JIT, md,
                    NULL) == PCRE2_ERROR_PARTIAL);
  CHECK(ov[0] == 2 && ov[1] == 6);
  CHECK(pcre2_jit_match(re, s, 6, 0, PCRE2_PARTIAL_SOFT, md, NULL) ==
        PCRE2_ERROR_PARTIAL);
  CHECK(ov[0] == 2 && ov[1] == 6);
  pcre2_match_data_free(md);
  pcre2_code_free(re);
}

static uint32_t options_of(const pcre2_code *re, uint32_t what) {
  uint32_t o = 0;
  CHECK(pcre2_pattern_info(re, what, &o) == 0);
  return o;
}

/* A bytewise copy of all PCRE2_INFO_SIZE bytes of `re`, as varnish makes. */
static pcre2_code *bytewise(const pcre2_code *re) {
  size_t size = 0;
  CHECK(pcre2_pattern_info(re, PCRE2_INFO_SIZE, &size) == 0);
  void *copy = malloc(size);
  CHECK(copy != NULL);
  memcpy(copy, re, size);
  return copy;
}

/* PCRE2_JIT_INVALID_UTF sets PCRE2_MATCH_INVALID_UTF on a pattern compiled
   without it, as upstream's pcre2_jit_compile does (#1286): pcre2_match and
   pcre2_jit_match then match an invalid UTF-8 subject, pcre2_dfa_match
   refuses the pattern, ALLOPTIONS reports the option and ARGOPTIONS does
   not, and copies made after the call keep it. */
static void invalid_utf(void) {
  pcre2_match_data *md = pcre2_match_data_create(2, NULL);
  PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
  PCRE2_SPTR s = (PCRE2_SPTR) "\xff" "abc";
  int ws[20];

  pcre2_code *re = compile("abc", PCRE2_UTF);
  CHECK(re != NULL);
  CHECK(pcre2_match(re, s, 4, 0, 0, md, NULL) == PCRE2_ERROR_UTF8_ERR21);
  CHECK(pcre2_dfa_match(re, s + 1, 3, 0, 0, md, NULL, ws, 20) == 1);
  pcre2_code *before = bytewise(re);
  CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE | PCRE2_JIT_INVALID_UTF) == 0);
  CHECK(pcre2_match(re, s, 4, 0, 0, md, NULL) == 1);
  CHECK(ov[0] == 1 && ov[1] == 4);
  CHECK(pcre2_jit_match(re, s, 4, 0, 0, md, NULL) == 1);
  CHECK(ov[0] == 1 && ov[1] == 4);
  CHECK(pcre2_dfa_match(re, s + 1, 3, 0, 0, md, NULL, ws, 20) ==
        PCRE2_ERROR_DFA_UINVALID_UTF);
  CHECK((options_of(re, PCRE2_INFO_ALLOPTIONS) & PCRE2_MATCH_INVALID_UTF) != 0);
  CHECK(options_of(re, PCRE2_INFO_ARGOPTIONS) == PCRE2_UTF);
  /* The option is set, so a repeat, and another mode, succeed. */
  CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE | PCRE2_JIT_INVALID_UTF) == 0);
  CHECK(pcre2_jit_compile(re, PCRE2_JIT_PARTIAL_SOFT) == 0);
  /* A bytewise copy made before the call does not have it. */
  CHECK(pcre2_match(before, s, 4, 0, 0, md, NULL) == PCRE2_ERROR_UTF8_ERR21);
  CHECK((options_of(before, PCRE2_INFO_ALLOPTIONS) & PCRE2_MATCH_INVALID_UTF) ==
        0);
  free(before);
  /* pcre2_code_copy keeps it (upstream copies overall_options), with no
     JIT mode. */
  pcre2_code *copy = pcre2_code_copy(re);
  CHECK(copy != NULL);
  CHECK(pcre2_match(copy, s, 4, 0, 0, md, NULL) == 1);
  CHECK(pcre2_jit_match(copy, s, 4, 0, 0, md, NULL) == PCRE2_ERROR_JIT_BADOPTION);
  CHECK((options_of(copy, PCRE2_INFO_ALLOPTIONS) & PCRE2_MATCH_INVALID_UTF) != 0);
  CHECK(options_of(copy, PCRE2_INFO_ARGOPTIONS) == PCRE2_UTF);
  /* So does a bytewise copy made after it, with its modes. */
  pcre2_code *after = bytewise(re);
  CHECK(pcre2_match(after, s, 4, 0, 0, md, NULL) == 1);
  CHECK(ov[0] == 1 && ov[1] == 4);
  CHECK(pcre2_jit_match(after, s, 4, 0, 0, md, NULL) == 1);
  CHECK(pcre2_dfa_match(after, s + 1, 3, 0, 0, md, NULL, ws, 20) ==
        PCRE2_ERROR_DFA_UINVALID_UTF);
  CHECK((options_of(after, PCRE2_INFO_ALLOPTIONS) & PCRE2_MATCH_INVALID_UTF) !=
        0);
  CHECK(options_of(after, PCRE2_INFO_ARGOPTIONS) == PCRE2_UTF);
  free(after);
  pcre2_code_free(copy);
  pcre2_code_free(re);

  /* On a pattern that is not UTF the option changes no pcre2_match result;
     upstream sets it all the same, and its DFA refuses the pattern. */
  re = compile("abc", 0);
  CHECK(re != NULL);
  CHECK(pcre2_jit_compile(re, PCRE2_JIT_INVALID_UTF) == 0);
  CHECK(pcre2_match(re, s, 4, 0, 0, md, NULL) == 1);
  CHECK(ov[0] == 1 && ov[1] == 4);
  CHECK(pcre2_dfa_match(re, s, 4, 0, 0, md, NULL, ws, 20) ==
        PCRE2_ERROR_DFA_UINVALID_UTF);
  /* Upstream's check before it: partial matching with ENDANCHORED. */
  CHECK(pcre2_dfa_match(re, s, 4, 0, PCRE2_PARTIAL_SOFT | PCRE2_ENDANCHORED, md,
                        NULL, ws, 20) == PCRE2_ERROR_BADOPTION);
  CHECK((options_of(re, PCRE2_INFO_ALLOPTIONS) &
         (PCRE2_MATCH_INVALID_UTF | PCRE2_UTF)) == PCRE2_MATCH_INVALID_UTF);
  CHECK(options_of(re, PCRE2_INFO_ARGOPTIONS) == 0);
  /* JIT_INVALID_UTF alone compiled no mode. */
  CHECK(pcre2_jit_match(re, s, 4, 0, 0, md, NULL) == PCRE2_ERROR_JIT_BADOPTION);
  copy = pcre2_code_copy(re);
  CHECK(pcre2_dfa_match(copy, s, 4, 0, 0, md, NULL, ws, 20) ==
        PCRE2_ERROR_DFA_UINVALID_UTF);
  pcre2_code_free(copy);
  pcre2_code_free(re);

  /* Compiled with MATCH_INVALID_UTF already: ARGOPTIONS keeps it, and
     JIT_INVALID_UTF after a mode is no error. */
  re = compile("abc", PCRE2_MATCH_INVALID_UTF);
  CHECK(re != NULL);
  CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE) == 0);
  CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE | PCRE2_JIT_INVALID_UTF) == 0);
  CHECK((options_of(re, PCRE2_INFO_ARGOPTIONS) & PCRE2_MATCH_INVALID_UTF) != 0);
  pcre2_code_free(re);

  /* UTF from (*UTF), not the options: ARGOPTIONS stays 0, as upstream's
     compile_options, on the pattern and on its copies. */
  re = compile("(*UTF)abc", 0);
  CHECK(re != NULL);
  CHECK(options_of(re, PCRE2_INFO_ARGOPTIONS) == 0);
  CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE | PCRE2_JIT_INVALID_UTF) == 0);
  CHECK(pcre2_match(re, s, 4, 0, 0, md, NULL) == 1);
  CHECK(options_of(re, PCRE2_INFO_ARGOPTIONS) == 0);
  CHECK((options_of(re, PCRE2_INFO_ALLOPTIONS) &
         (PCRE2_MATCH_INVALID_UTF | PCRE2_UTF)) ==
        (PCRE2_MATCH_INVALID_UTF | PCRE2_UTF));
  copy = pcre2_code_copy(re);
  CHECK(options_of(copy, PCRE2_INFO_ARGOPTIONS) == 0);
  after = bytewise(re);
  CHECK(options_of(after, PCRE2_INFO_ARGOPTIONS) == 0);
  CHECK(pcre2_match(after, s, 4, 0, 0, md, NULL) == 1);
  free(after);
  after = bytewise(copy);
  CHECK(options_of(after, PCRE2_INFO_ARGOPTIONS) == 0);
  CHECK(pcre2_match(after, s, 4, 0, 0, md, NULL) == 1);
  free(after);
  pcre2_code_free(copy);
  pcre2_code_free(re);

  /* The BADOPTION rule changed nothing: the option is not set. */
  re = compile("abc", PCRE2_UTF);
  CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE) == 0);
  CHECK(pcre2_jit_compile(re, PCRE2_JIT_INVALID_UTF) == PCRE2_ERROR_JIT_BADOPTION);
  CHECK(pcre2_match(re, s, 4, 0, 0, md, NULL) == PCRE2_ERROR_UTF8_ERR21);
  CHECK((options_of(re, PCRE2_INFO_ALLOPTIONS) & PCRE2_MATCH_INVALID_UTF) == 0);
  pcre2_code_free(re);
  pcre2_match_data_free(md);
}

static size_t jit_size(const pcre2_code *re) {
  size_t size = 1;
  CHECK(pcre2_pattern_info(re, PCRE2_INFO_JITSIZE, &size) == 0);
  return size;
}

/* A (*NO_JIT) pattern is never JIT-compiled, as upstream (#1297):
   jit_compile returns 0 for every mode, JITSIZE stays 0, jit_match is
   JIT_BADOPTION, and pcre2_match matches. JIT_INVALID_UTF still sets
   MATCH_INVALID_UTF, and with no mode compiled, a second call after a mode
   is no error. */
static void no_jit(void) {
  pcre2_match_data *md = pcre2_match_data_create(2, NULL);
  PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
  PCRE2_SPTR s = (PCRE2_SPTR) "\xff" "abc";

  pcre2_code *re = compile("(*NO_JIT)abc", 0);
  CHECK(re != NULL);
  CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE) == 0);
  CHECK(pcre2_jit_compile(re, PCRE2_JIT_PARTIAL_SOFT | PCRE2_JIT_PARTIAL_HARD) ==
        0);
  CHECK(jit_size(re) == 0);
  CHECK(pcre2_jit_match(re, s, 4, 0, 0, md, NULL) == PCRE2_ERROR_JIT_BADOPTION);
  CHECK(pcre2_jit_match(re, s, 3, 0, PCRE2_PARTIAL_HARD, md, NULL) ==
        PCRE2_ERROR_JIT_BADOPTION);
  CHECK(pcre2_match(re, s, 4, 0, 0, md, NULL) == 1);
  CHECK(ov[0] == 1 && ov[1] == 4);
  pcre2_code_free(re);

  /* The flag is the pattern's: the same pattern without it compiles. */
  re = compile("abc", 0);
  CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE) == 0);
  CHECK(jit_size(re) != 0);
  CHECK(pcre2_jit_match(re, s, 4, 0, 0, md, NULL) == 1);
  pcre2_code_free(re);

  re = compile("(*NO_JIT)abc", PCRE2_UTF);
  CHECK(re != NULL);
  CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE) == 0);
  CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE | PCRE2_JIT_INVALID_UTF) == 0);
  CHECK(jit_size(re) == 0);
  CHECK((options_of(re, PCRE2_INFO_ALLOPTIONS) & PCRE2_MATCH_INVALID_UTF) != 0);
  CHECK(options_of(re, PCRE2_INFO_ARGOPTIONS) == PCRE2_UTF);
  CHECK(pcre2_match(re, s, 4, 0, 0, md, NULL) == 1);
  CHECK(ov[0] == 1 && ov[1] == 4);
  CHECK(pcre2_jit_match(re, s, 4, 0, 0, md, NULL) == PCRE2_ERROR_JIT_BADOPTION);
  pcre2_code_free(re);
  pcre2_match_data_free(md);
}

/* A (*scan_substring:) pattern's native code answers only with NOTEOL off
   (BT-scs, #1917): with it the VM takes the attempt (docs/jit.md JS8), so
   the match is the same with and without the JIT, with and without
   NOTEOL. */
static void scs_noteol(void) {
  static const char *const pats[] = {"(a+)(*scs:(1)a)b", "(a)(b)(*scs:(1,2)[ab]*)x"};
  static const char *const subs[] = {"xaab", "abx"};
  for (int i = 0; i < 2; i++) {
    pcre2_code *re = compile(pats[i], 0);
    CHECK(re != NULL);
    CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE) == 0);
    pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
    PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
    PCRE2_SPTR s = (PCRE2_SPTR)subs[i];
    size_t len = strlen(subs[i]);
    /* The code is made once the calls' work repays it (docs/jit.md 3.7):
       after warm, the second call runs it, the third has NOTEOL. */
    warm(re, md, subs[i]);
    for (uint32_t o = 0; o < 3; o++) {
      uint32_t eol = o == 2 ? PCRE2_NOTEOL : 0;
      int vm = pcre2_match(re, s, len, 0, eol | PCRE2_NO_JIT, md, NULL);
      PCRE2_SIZE v0 = ov[0], v1 = ov[1];
      int jit = pcre2_jit_match(re, s, len, 0, eol, md, NULL);
      CHECK(vm == jit);
      CHECK(vm < 1 || (ov[0] == v0 && ov[1] == v1));
    }
    pcre2_match_data_free(md);
    pcre2_code_free(re);
  }
}

/* An unnamed (*ACCEPT) in a /u pattern (BT-accept-u, #2092): its native
   code bails at a character at or above U+0080 and the VM takes that
   attempt, so the match is the same with and without the JIT, over ASCII
   subjects and ones with wide characters, under NOTEMPTY and
   NOTEMPTY_ATSTART too, and so is pcre2_match's under ENDANCHORED
   (which pcre2_jit_match does not take). Since BT-accept-u S2 (#2120)
   an (*ACCEPT) beside recursion too, returning through the call. */
static void accept_utf(void) {
  static const char *const pats[] = {"(?<=a(*ACCEPT)b)c", "(.(*ACCEPT))*5",
                                     "^(?(?=(a)(*ACCEPT))abc|def)",
                                     "(?1)(?:(b(*ACCEPT))){0}c",
                                     "(?:(?1)|B)(A(*ACCEPT)XX|C)D"};
  static const char *const subs[] = {"xacd", "x\xc3\xa9" "acd", "\xe2\x82\xac" "5",
                                     "abc", "\xc3\xa9" "def", "\xc3\xa9" "BAD",
                                     "xbc\xe2\x82\xac"};
  static const uint32_t flags[] = {0, 0, PCRE2_NOTEMPTY, PCRE2_NOTEMPTY_ATSTART};
  for (int i = 0; i < 5; i++) {
    pcre2_code *re = compile(pats[i], PCRE2_UTF);
    CHECK(re != NULL);
    CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE) == 0);
    pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
    PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
    warm(re, md, subs[0]);
    for (int j = 0; j < 7; j++) {
      PCRE2_SPTR s = (PCRE2_SPTR)subs[j];
      size_t len = strlen(subs[j]);
      /* The code was made in warm (docs/jit.md 3.7), and every later
         call runs it. */
      for (int o = 0; o < 4; o++) {
        int vm = pcre2_match(re, s, len, 0, flags[o] | PCRE2_NO_JIT, md, NULL);
        PCRE2_SIZE v0 = ov[0], v1 = ov[1];
        int jit = pcre2_jit_match(re, s, len, 0, flags[o], md, NULL);
        CHECK(vm == jit);
        CHECK(vm < 1 || (ov[0] == v0 && ov[1] == v1));
      }
      int vm = pcre2_match(re, s, len, 0, PCRE2_ENDANCHORED | PCRE2_NO_JIT, md, NULL);
      PCRE2_SIZE v0 = ov[0], v1 = ov[1];
      int jit = pcre2_match(re, s, len, 0, PCRE2_ENDANCHORED, md, NULL);
      CHECK(vm == jit);
      CHECK(vm < 1 || (ov[0] == v0 && ov[1] == v1));
    }
    pcre2_match_data_free(md);
    pcre2_code_free(re);
  }
}

/* A lookaround group or an atomic group beside recursion in a /u pattern
   (BT-grp-ur, #2149): its native code bails at a character at or above
   U+0080 and the VM takes that attempt, so the match is the same with and
   without the JIT, over ASCII subjects and ones with wide characters,
   under NOTEMPTY and NOTEMPTY_ATSTART too. */
static void group_rec_utf(void) {
  static const char *const pats[] = {"(?<=b(?1))(a)", "^(a)(?1)++ab",
                                     "(?>a|ab)(c)(?1)?d", "(?!x\\d)(\\w)(?1)?z"};
  static const char *const subs[] = {"xba", "b\xc3\xa9" "a ba", "aaab",
                                     "\xe2\x82\xac" "abcd acd", "x1az abz",
                                     "\xc3\xa9\xc3\xa9z", ""};
  static const uint32_t flags[] = {0, 0, PCRE2_NOTEMPTY, PCRE2_NOTEMPTY_ATSTART};
  for (int i = 0; i < 4; i++) {
    pcre2_code *re = compile(pats[i], PCRE2_UTF);
    CHECK(re != NULL);
    CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE) == 0);
    pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
    PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
    warm(re, md, subs[0]);
    for (int j = 0; j < 7; j++) {
      PCRE2_SPTR s = (PCRE2_SPTR)subs[j];
      size_t len = strlen(subs[j]);
      /* The code was made in warm (docs/jit.md 3.7), and every later
         call runs it. */
      for (int o = 0; o < 4; o++) {
        int vm = pcre2_match(re, s, len, 0, flags[o] | PCRE2_NO_JIT, md, NULL);
        PCRE2_SIZE v0 = ov[0], v1 = ov[1];
        int jit = pcre2_jit_match(re, s, len, 0, flags[o], md, NULL);
        CHECK(vm == jit);
        CHECK(vm < 1 || (ov[0] == v0 && ov[1] == v1));
      }
    }
    pcre2_match_data_free(md);
    pcre2_code_free(re);
  }
}

/* Unnamed cutting verbs beside recursion in a /u pattern (BT-verbs-ur,
   #2171): its native code bails at a character at or above U+0080 and the
   VM takes that attempt, so the match is the same with and without the
   JIT, over ASCII subjects and ones with wide characters, under NOTEMPTY
   and NOTEMPTY_ATSTART too. The last four patterns' native attempts end
   with (*SKIP)'s or (*PRUNE)'s outcome, which the search acts on (#2183):
   a skip past the attempt's start, a prune, and a skip at the start. */
static void verb_rec_utf(void) {
  static const char *const pats[] = {"(?1)(A(*COMMIT)|B)D",
                                     "(?:(a(*SKIP)b)){0}(?:(?1)|ac)",
                                     "a(*COMMIT)b(?1)(c)", "(a(*COMMIT)b|c(?1))d",
                                     "(a)a(*SKIP)x(?1)|ab", "(a)(*PRUNE)x|a(?1)|b",
                                     "(*SKIP)a(?1)|(b)", "(a)a(*SKIP)c(?1)|ab"};
  static const char *const subs[] = {"XABD", "AB\xc3\xa9" "D ABXABD", "aac xab",
                                     "\xe2\x82\xac" "aabcc", "ccabd cad",
                                     "\xc3\xa9\xc3\xa9" "d", "",
                                     "\xc3\xa9" "aab", "\xc3\xa9" "xb",
                                     "aab\xc3\xa9" "aacaa"};
  /* Pattern 4 + k on subject on[k]: the match's start, or -1 for no
     match. Without the verb each would match earlier (at 3, 2, 3 and 1). */
  static const int on[] = {7, 7, 8, 9};
  static const int want[] = {-1, 4, -1, 5};
  static const uint32_t flags[] = {0, 0, PCRE2_NOTEMPTY, PCRE2_NOTEMPTY_ATSTART};
  for (int i = 0; i < 8; i++) {
    pcre2_code *re = compile(pats[i], PCRE2_UTF);
    CHECK(re != NULL);
    CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE) == 0);
    pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
    PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
    warm(re, md, subs[0]);
    for (int j = 0; j < 10; j++) {
      PCRE2_SPTR s = (PCRE2_SPTR)subs[j];
      size_t len = strlen(subs[j]);
      /* The code was made in warm (docs/jit.md 3.7), and every later
         call runs it. */
      for (int o = 0; o < 4; o++) {
        int vm = pcre2_match(re, s, len, 0, flags[o] | PCRE2_NO_JIT, md, NULL);
        PCRE2_SIZE v0 = ov[0], v1 = ov[1];
        int jit = pcre2_jit_match(re, s, len, 0, flags[o], md, NULL);
        CHECK(vm == jit);
        CHECK(vm < 1 || (ov[0] == v0 && ov[1] == v1));
        if (i >= 4 && j == on[i - 4] && o == 1) {
          CHECK(want[i - 4] < 0 ? jit == PCRE2_ERROR_NOMATCH
                                : jit > 0 && ov[0] == (PCRE2_SIZE)want[i - 4]);
        }
      }
    }
    pcre2_match_data_free(md);
    pcre2_code_free(re);
  }
}

/* A (*MARK:NAME) beside recursion (BT-mark-rec, #2328): its native code
   keeps the mark across a call's return, as the VM does, so the result,
   the match and the mark (on a match and on no match) are the same with
   and without the JIT. The first pattern is testinput2's; the second sets
   its mark only inside the called group, and with NO_START_OPTIMIZE the
   mark is X on "abc". */
static void mark_rec(void) {
  static const char *const pats[] = {"(?>this line\\s*((?R)|)(*MARK:A))",
                                     "(?(DEFINE)(a(*MARK:X)))(?1)b",
                                     "(a(*MARK:Y)|b)(?1)c", "(*MARK:A)(a|b(?1))c"};
  static const char *const subs[] = {"this line this line", "abc", "xaab",
                                     "aac bac", "abac", "bbac", "x"};
  for (int i = 0; i < 4; i++) {
    pcre2_code *re = compile(pats[i], PCRE2_NO_START_OPTIMIZE);
    CHECK(re != NULL);
    CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE) == 0);
    pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
    PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
    warm(re, md, subs[0]);
    for (int j = 0; j < 7; j++) {
      PCRE2_SPTR s = (PCRE2_SPTR)subs[j];
      size_t len = strlen(subs[j]);
      int vm = pcre2_match(re, s, len, 0, PCRE2_NO_JIT, md, NULL);
      PCRE2_SIZE v0 = ov[0], v1 = ov[1];
      PCRE2_SPTR vmk = pcre2_get_mark(md);
      char vmark[16] = "";
      if (vmk != NULL) {
        snprintf(vmark, sizeof vmark, "%s", (const char *)vmk);
      }
      int jit = pcre2_jit_match(re, s, len, 0, 0, md, NULL);
      PCRE2_SPTR jmk = pcre2_get_mark(md);
      CHECK(vm == jit);
      CHECK(vm < 1 || (ov[0] == v0 && ov[1] == v1));
      CHECK((vmk == NULL) == (jmk == NULL));
      CHECK(jmk == NULL || strcmp(vmark, (const char *)jmk) == 0);
      if (i == 1 && j == 1) {
        CHECK(jit > 0 && ov[0] == 0 && ov[1] == 2 && jmk != NULL && strcmp((const char *)jmk, "X") == 0);
      }
    }
    pcre2_match_data_free(md);
    pcre2_code_free(re);
  }
}

/* A (*SKIP:NAME) beside recursion (#2329): the result, the match and the
   mark are the same with and without the JIT. The first pattern is
   testinput2's: the search finds the mark inside the call, and the cut
   makes the call fail. In the second the mark is set inside a call and
   the skip is outside it; in the third the mark is outside and the skip
   inside. A search that meets a call's frame before its mark bails, and
   the VM runs that attempt again. In the fourth the mark and the skip are
   outside every call, so no call is open below the found mark and the
   attempt ends as a (*SKIP) at it. */
static void skip_rec(void) {
  static const char *const pats[] = {"(?:(a(*MARK:X)a+(*SKIP:X)b)){0}(?:(?1)|aac)",
                                     "(?(DEFINE)(a(*MARK:X)))(?1)a+(*SKIP:X)b|a+c",
                                     "(?(DEFINE)(a+(*SKIP:X)b))a(*MARK:X)(?1)|a+c",
                                     "a(*MARK:X)a+(*SKIP:X)b|(x)(?1)|a+c"};
  static const char *const subs[] = {"aac", "aaab", "aaac", "xaaaab", "ab", "c"};
  for (int i = 0; i < 4; i++) {
    pcre2_code *re = compile(pats[i], 0);
    CHECK(re != NULL);
    CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE) == 0);
    pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
    PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
    warm(re, md, subs[0]);
    for (int j = 0; j < 6; j++) {
      PCRE2_SPTR s = (PCRE2_SPTR)subs[j];
      size_t len = strlen(subs[j]);
      int vm = pcre2_match(re, s, len, 0, PCRE2_NO_JIT, md, NULL);
      PCRE2_SIZE v0 = ov[0], v1 = ov[1];
      PCRE2_SPTR vmk = pcre2_get_mark(md);
      char vmark[16] = "";
      if (vmk != NULL) {
        snprintf(vmark, sizeof vmark, "%s", (const char *)vmk);
      }
      int jit = pcre2_jit_match(re, s, len, 0, 0, md, NULL);
      PCRE2_SPTR jmk = pcre2_get_mark(md);
      CHECK(vm == jit);
      CHECK(vm < 1 || (ov[0] == v0 && ov[1] == v1));
      CHECK((vmk == NULL) == (jmk == NULL));
      CHECK(jmk == NULL || strcmp(vmark, (const char *)jmk) == 0);
      if (i == 0 && j == 0) {
        CHECK(jit > 0 && ov[0] == 0 && ov[1] == 3 && jmk == NULL);
      }
    }
    pcre2_match_data_free(md);
    pcre2_code_free(re);
  }
}

/* A scoped (*THEN) beside recursion (BT-recurse-then, #2423): its native
   code cuts to the alternative's choice point at the verb's call level,
   as the VM does, so the result and the match are the same with and
   without the JIT. The first pattern is testinput2's; in the second, the
   call's (*THEN) fails "ac" over to the alternative inside the call, so
   "acac" matches whole. */
static void then_rec(void) {
  static const char *const pats[] = {"^(X(*THEN)Y|AB){0}(?1)", "(a(*THEN)b|ac)(?1)",
                                     "(x(*THEN)y|xz)(?1)(?1)",
                                     "(?:a(*THEN)b|ac)(?1)(x(*THEN)y|xz)"};
  static const char *const subs[] = {"XY", "acac", "AB", "XAB", "xyxzxy",
                                     "acxzxy", "abxyxz", "x"};
  for (int i = 0; i < 4; i++) {
    pcre2_code *re = compile(pats[i], 0);
    CHECK(re != NULL);
    CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE) == 0);
    pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
    PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
    warm(re, md, subs[0]);
    for (int j = 0; j < 8; j++) {
      PCRE2_SPTR s = (PCRE2_SPTR)subs[j];
      size_t len = strlen(subs[j]);
      int vm = pcre2_match(re, s, len, 0, PCRE2_NO_JIT, md, NULL);
      PCRE2_SIZE v0 = ov[0], v1 = ov[1];
      int jit = pcre2_jit_match(re, s, len, 0, 0, md, NULL);
      CHECK(vm == jit);
      CHECK(vm < 1 || (ov[0] == v0 && ov[1] == v1));
      if (i == 1 && j == 1) {
        CHECK(jit > 0 && ov[0] == 0 && ov[1] == 4);
      }
    }
    pcre2_match_data_free(md);
    pcre2_code_free(re);
  }
}

static int stack_calls;
static void *stack_data;
static int callout_calls[2];

static int count_callout(pcre2_callout_block *block, void *data) {
  (void)block;
  callout_calls[*(int *)data]++;
  return 0;
}

/* A stack callback that points the context's callout at the second
   counter: the match it runs for keeps the callout it started with. */
static pcre2_jit_stack *swap_callout(void *data) {
  static int second = 1;
  stack_calls++;
  pcre2_set_callout((pcre2_match_context *)data, count_callout, &second);
  return NULL;
}

/* The callout a JIT match runs with is read before the stack callback, as
   upstream's pcre2_jit_match reads it, so a callback that changes the
   context changes only later matches. */
static void stack_callback_changes_context(void) {
  static int first = 0;
  pcre2_match_context *mctx = pcre2_match_context_create(NULL);
  pcre2_match_data *md = pcre2_match_data_create(2, NULL);
  pcre2_code *re = compile("a(?C1)b", 0);
  CHECK(mctx != NULL && md != NULL && re != NULL);
  CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE) == 0);
  pcre2_set_callout(mctx, count_callout, &first);
  pcre2_jit_stack_assign(mctx, swap_callout, mctx);
  stack_calls = 0;
  CHECK(pcre2_match(re, (PCRE2_SPTR) "ab", 2, 0, 0, md, mctx) == 1);
  CHECK(stack_calls == 1);
  CHECK(callout_calls[0] == 1 && callout_calls[1] == 0);
  CHECK(pcre2_jit_match(re, (PCRE2_SPTR) "ab", 2, 0, 0, md, mctx) == 1);
  CHECK(stack_calls == 2);
  CHECK(callout_calls[0] == 1 && callout_calls[1] == 1);
  pcre2_code_free(re);
  pcre2_match_data_free(md);
  pcre2_match_context_free(mctx);
}

static pcre2_jit_stack *count_stack(void *data) {
  stack_calls++;
  stack_data = data;
  return (pcre2_jit_stack *)data;
}

/* The JIT stack callback (#1298) is called once per JIT match, as upstream's
   pcre2_jit_match calls it: by pcre2_jit_match with a compiled mode, and by
   pcre2_match on a JIT-compiled pattern with options upstream's JIT takes.
   It gets the data it was assigned with. It is not called on JIT_BADOPTION,
   under PCRE2_NO_JIT or ANCHORED, on a (*NO_JIT) pattern, on a call
   upstream's pcre2_match refuses before its JIT branch, with no callback
   (php assigns the stack as the data), or with a NULL context. */
static void stack_callback(void) {
  pcre2_match_context *mctx = pcre2_match_context_create(NULL);
  pcre2_jit_stack *js = pcre2_jit_stack_create(32 * 1024, 64 * 1024, NULL);
  pcre2_match_data *md = pcre2_match_data_create(2, NULL);
  PCRE2_SPTR s = (PCRE2_SPTR) "xabcx";
  CHECK(mctx != NULL && js != NULL && md != NULL);
  pcre2_code *re = compile("abc", 0);
  CHECK(re != NULL);
  pcre2_jit_stack_assign(mctx, count_stack, js);

  /* Not JIT-compiled: no call. */
  CHECK(pcre2_jit_match(re, s, 5, 0, 0, md, mctx) == PCRE2_ERROR_JIT_BADOPTION);
  CHECK(pcre2_match(re, s, 5, 0, 0, md, mctx) == 1);
  CHECK(stack_calls == 0);

  CHECK(pcre2_jit_compile(re, PCRE2_JIT_COMPLETE) == 0);
  CHECK(pcre2_jit_match(re, s, 5, 0, 0, md, mctx) == 1);
  CHECK(stack_calls == 1);
  /* The callback gets the data pcre2_jit_stack_assign was given. */
  CHECK(stack_data == js);
  stack_data = NULL;
  CHECK(pcre2_match(re, s, 5, 0, 0, md, mctx) == 1);
  CHECK(stack_calls == 2);
  CHECK(stack_data == js);
  stack_data = NULL;
  CHECK(pcre2_match(re, s, 5, 0, PCRE2_NOTBOL, md, mctx) == 1);
  CHECK(stack_calls == 3);
  /* Options upstream's JIT does not take run the interpreter. */
  CHECK(pcre2_match(re, s, 5, 0, PCRE2_NO_JIT, md, mctx) == 1);
  CHECK(pcre2_match(re, s, 5, 0, PCRE2_ANCHORED, md, mctx) ==
        PCRE2_ERROR_NOMATCH);
  CHECK(stack_calls == 3);
  /* A mode not compiled: no call either way. */
  CHECK(pcre2_jit_match(re, s, 3, 0, PCRE2_PARTIAL_HARD, md, mctx) ==
        PCRE2_ERROR_JIT_BADOPTION);
  CHECK(pcre2_match(re, s, 3, 0, PCRE2_PARTIAL_HARD, md, mctx) ==
        PCRE2_ERROR_PARTIAL);
  CHECK(stack_calls == 3);
  /* A NULL context has no callback. */
  CHECK(pcre2_jit_match(re, s, 5, 0, 0, md, NULL) == 1);
  CHECK(stack_calls == 3);
  /* A (*NO_JIT) pattern gets no mode (#1297), so no call either way. */
  {
    pcre2_code *nj = compile("(*NO_JIT)abc", 0);
    CHECK(nj != NULL);
    CHECK(pcre2_jit_compile(nj, PCRE2_JIT_COMPLETE) == 0);
    CHECK(pcre2_jit_match(nj, s, 5, 0, 0, md, mctx) == PCRE2_ERROR_JIT_BADOPTION);
    CHECK(pcre2_match(nj, s, 5, 0, 0, md, mctx) == 1);
    CHECK(stack_calls == 3);
    pcre2_code_free(nj);
  }
  /* Calls upstream's pcre2_match refuses before its JIT branch make no
     call: partial matching with ENDANCHORED, and an offset limit on a
     pattern compiled without USE_OFFSET_LIMIT. */
  {
    pcre2_code *ea = compile("abc", PCRE2_ENDANCHORED);
    CHECK(ea != NULL);
    CHECK(pcre2_jit_compile(ea, PCRE2_JIT_COMPLETE | PCRE2_JIT_PARTIAL_HARD) == 0);
    CHECK(pcre2_match(ea, s, 5, 0, PCRE2_PARTIAL_HARD, md, mctx) == PCRE2_ERROR_BADOPTION);
    CHECK(stack_calls == 3);
    pcre2_code_free(ea);
    pcre2_match_context *lim = pcre2_match_context_copy(mctx);
    CHECK(lim != NULL);
    CHECK(pcre2_set_offset_limit(lim, 2) == 0);
    CHECK(pcre2_match(re, s, 5, 0, 0, md, lim) == PCRE2_ERROR_BADOFFSETLIMIT);
    CHECK(stack_calls == 3);
    pcre2_match_context_free(lim);
  }

  /* A copy of the context keeps it. */
  pcre2_match_context *copy = pcre2_match_context_copy(mctx);
  CHECK(copy != NULL);
  CHECK(pcre2_jit_match(re, s, 5, 0, 0, md, copy) == 1);
  CHECK(stack_calls == 4);
  CHECK(stack_data == js);
  pcre2_match_context_free(copy);

  /* php's call: no callback, the stack as the data. */
  pcre2_jit_stack_assign(mctx, NULL, js);
  CHECK(pcre2_jit_match(re, s, 5, 0, 0, md, mctx) == 1);
  CHECK(stack_calls == 4);
  /* A NULL context is ignored. */
  pcre2_jit_stack_assign(NULL, count_stack, NULL);

  pcre2_code_free(re);
  pcre2_match_data_free(md);
  pcre2_jit_stack_free(js);
  pcre2_match_context_free(mctx);
}

int main(void) {
  config();
  haproxy();
  php();
  modes();
  negative();
  interpreter_result();
  invalid_utf();
  no_jit();
  scs_noteol();
  accept_utf();
  group_rec_utf();
  verb_rec_utf();
  mark_rec();
  skip_rec();
  then_rec();
  stack_callback();
  stack_callback_changes_context();
  return report();
}
