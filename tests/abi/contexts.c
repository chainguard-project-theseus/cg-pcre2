/* tests/abi/contexts.c: the general, compile and match contexts and the
pcre2_set_* setters through include/pcre2.h (ci/abi.sh). A counting
allocator checks that a general context's malloc serves the object blocks
made from it and that its free gets every one back. Every check prints a
line; the exit status is the number of failures. */

#define PCRE2_CODE_UNIT_WIDTH 8
#include <pcre2.h>

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "check.h"

/* The counting allocator; memory_data points to one of these. */
struct counts {
  int mallocs;
  int frees;
  int fail;     /* malloc returns NULL */
  int bad_data; /* calls that saw a different memory_data */
};

static struct counts counts;

static void *count_malloc(size_t size, void *data) {
  struct counts *c = data;
  if (c != &counts) counts.bad_data++;
  if (c->fail) return NULL;
  c->mallocs++;
  return malloc(size);
}

static void count_free(void *block, void *data) {
  struct counts *c = data;
  if (c != &counts) counts.bad_data++;
  if (block != NULL) c->frees++;
  free(block);
}

static int guard_calls;
static int guard_fn(uint32_t depth, void *data) {
  (void)data;
  guard_calls++;
  return depth > 10;
}

static int callout_fn(pcre2_callout_block *block, void *data) {
  (void)block;
  (void)data;
  return 0;
}

static void lifecycle(void) {
  /* NULL general context: libc's allocator, upstream's defaults. */
  pcre2_compile_context *cc = pcre2_compile_context_create(NULL);
  pcre2_match_context *mc = pcre2_match_context_create(NULL);
  pcre2_general_context *gc = pcre2_general_context_create(NULL, NULL, NULL);
  CHECK(cc != NULL && mc != NULL && gc != NULL);
  pcre2_compile_context *cc2 = pcre2_compile_context_copy(cc);
  pcre2_match_context *mc2 = pcre2_match_context_copy(mc);
  pcre2_general_context *gc2 = pcre2_general_context_copy(gc);
  CHECK(cc2 != NULL && cc2 != cc);
  CHECK(mc2 != NULL && mc2 != mc);
  CHECK(gc2 != NULL && gc2 != gc);
  pcre2_compile_context_free(cc);
  pcre2_compile_context_free(cc2);
  pcre2_match_context_free(mc);
  pcre2_match_context_free(mc2);
  pcre2_general_context_free(gc);
  pcre2_general_context_free(gc2);

  /* Negative: copies of NULL give NULL; frees of NULL are no-ops. */
  CHECK(pcre2_compile_context_copy(NULL) == NULL);
  CHECK(pcre2_match_context_copy(NULL) == NULL);
  CHECK(pcre2_general_context_copy(NULL) == NULL);
  pcre2_compile_context_free(NULL);
  pcre2_match_context_free(NULL);
  pcre2_general_context_free(NULL);
}

static void setters(void) {
  static uint8_t tables[1088];
  pcre2_compile_context *cc = pcre2_compile_context_create(NULL);
  pcre2_match_context *mc = pcre2_match_context_create(NULL);
  CHECK(cc != NULL && mc != NULL);

  /* Compile context setters accept upstream's values. */
  CHECK(pcre2_set_bsr(cc, PCRE2_BSR_ANYCRLF) == 0);
  CHECK(pcre2_set_bsr(cc, PCRE2_BSR_UNICODE) == 0);
  for (uint32_t nl = PCRE2_NEWLINE_CR; nl <= PCRE2_NEWLINE_NUL; nl++)
    CHECK(pcre2_set_newline(cc, nl) == 0);
  CHECK(pcre2_set_character_tables(cc, tables) == 0);
  CHECK(pcre2_set_character_tables(cc, NULL) == 0);
  CHECK(pcre2_set_compile_extra_options(cc, PCRE2_EXTRA_MATCH_WORD) == 0);
  CHECK(pcre2_set_parens_nest_limit(cc, 10) == 0);
  CHECK(pcre2_set_max_pattern_length(cc, 100) == 0);
  CHECK(pcre2_set_max_pattern_compiled_length(cc, 1000) == 0);
  CHECK(pcre2_set_max_varlookbehind(cc, 20) == 0);
  CHECK(pcre2_set_optimize(cc, PCRE2_OPTIMIZATION_NONE) == 0);
  CHECK(pcre2_set_optimize(cc, PCRE2_OPTIMIZATION_FULL) == 0);
  CHECK(pcre2_set_optimize(cc, PCRE2_AUTO_POSSESS_OFF) == 0);
  CHECK(pcre2_set_optimize(cc, PCRE2_START_OPTIMIZE) == 0);
  CHECK(pcre2_set_compile_recursion_guard(cc, guard_fn, NULL) == 0);
  CHECK(pcre2_set_compile_recursion_guard(cc, NULL, NULL) == 0);

  /* Match context setters. */
  CHECK(pcre2_set_match_limit(mc, 1000) == 0);
  CHECK(pcre2_set_depth_limit(mc, 100) == 0);
  CHECK(pcre2_set_recursion_limit(mc, 100) == 0);
  CHECK(pcre2_set_heap_limit(mc, 10) == 0);
  CHECK(pcre2_set_offset_limit(mc, 5) == 0);
  CHECK(pcre2_set_callout(mc, callout_fn, &counts) == 0);
  CHECK(pcre2_set_callout(mc, NULL, NULL) == 0);
  CHECK(pcre2_set_substitute_callout(mc, NULL, NULL) == 0);
  CHECK(pcre2_set_substitute_case_callout(mc, NULL, NULL) == 0);
  /* Obsolete: a no-op, NULL context included. */
  CHECK(pcre2_set_recursion_memory_management(mc, NULL, NULL, NULL) == 0);
  CHECK(pcre2_set_recursion_memory_management(NULL, NULL, NULL, NULL) == 0);

  /* Negative: bad values. */
  CHECK(pcre2_set_bsr(cc, 0) == PCRE2_ERROR_BADDATA);
  CHECK(pcre2_set_bsr(cc, 3) == PCRE2_ERROR_BADDATA);
  CHECK(pcre2_set_newline(cc, 0) == PCRE2_ERROR_BADDATA);
  CHECK(pcre2_set_newline(cc, 7) == PCRE2_ERROR_BADDATA);
  CHECK(pcre2_set_newline(cc, 0xffffffffu) == PCRE2_ERROR_BADDATA);
  CHECK(pcre2_set_optimize(cc, 2) == PCRE2_ERROR_BADOPTION);
  CHECK(pcre2_set_optimize(cc, PCRE2_START_OPTIMIZE_OFF + 1) ==
        PCRE2_ERROR_BADOPTION);

  /* Negative: NULL contexts. */
  CHECK(pcre2_set_bsr(NULL, PCRE2_BSR_UNICODE) == PCRE2_ERROR_NULL);
  CHECK(pcre2_set_newline(NULL, PCRE2_NEWLINE_LF) == PCRE2_ERROR_NULL);
  CHECK(pcre2_set_optimize(NULL, PCRE2_OPTIMIZATION_FULL) == PCRE2_ERROR_NULL);
  CHECK(pcre2_set_max_pattern_length(NULL, 1) == PCRE2_ERROR_NULL);
  CHECK(pcre2_set_match_limit(NULL, 1) == PCRE2_ERROR_NULL);
  CHECK(pcre2_set_offset_limit(NULL, 1) == PCRE2_ERROR_NULL);
  CHECK(pcre2_set_callout(NULL, NULL, NULL) == PCRE2_ERROR_NULL);

  /* Negative: foreign pointers (a context of the other kind, and zeroed
     memory) are refused and not written. */
  pcre2_compile_context *mc_as_cc = (pcre2_compile_context *)(void *)mc;
  pcre2_match_context *cc_as_mc = (pcre2_match_context *)(void *)cc;
  uint64_t zeros[32] = {0};
  pcre2_compile_context *fake_cc = (pcre2_compile_context *)(void *)zeros;
  pcre2_match_context *fake_mc = (pcre2_match_context *)(void *)zeros;
  pcre2_general_context *fake_gc = (pcre2_general_context *)(void *)zeros;
  CHECK(pcre2_set_bsr(mc_as_cc, PCRE2_BSR_UNICODE) == PCRE2_ERROR_BADMAGIC);
  CHECK(pcre2_set_newline(mc_as_cc, 1) == PCRE2_ERROR_BADMAGIC);
  CHECK(pcre2_set_parens_nest_limit(fake_cc, 1) == PCRE2_ERROR_BADMAGIC);
  CHECK(pcre2_set_character_tables(fake_cc, tables) == PCRE2_ERROR_BADMAGIC);
  CHECK(pcre2_set_match_limit(cc_as_mc, 1) == PCRE2_ERROR_BADMAGIC);
  CHECK(pcre2_set_heap_limit(fake_mc, 1) == PCRE2_ERROR_BADMAGIC);
  CHECK(pcre2_set_substitute_callout(fake_mc, NULL, NULL) ==
        PCRE2_ERROR_BADMAGIC);
  CHECK(pcre2_compile_context_copy(mc_as_cc) == NULL);
  CHECK(pcre2_match_context_copy(fake_mc) == NULL);
  CHECK(pcre2_general_context_copy(fake_gc) == NULL);
  CHECK(pcre2_compile_context_create(fake_gc) == NULL);
  CHECK(pcre2_match_context_create(fake_gc) == NULL);
  CHECK(pcre2_match_data_create(1, fake_gc) == NULL);
  pcre2_compile_context_free(mc_as_cc);
  pcre2_general_context_free(fake_gc);
  int untouched = 1;
  for (int i = 0; i < 32; i++) untouched &= zeros[i] == 0;
  CHECK(untouched);

  pcre2_compile_context_free(cc);
  pcre2_match_context_free(mc);
}

static void compile_reads_context(void) {
  int err = -7;
  PCRE2_SIZE off = 99;
  pcre2_compile_context *cc = pcre2_compile_context_create(NULL);
  pcre2_match_context *mc = pcre2_match_context_create(NULL);
  CHECK(cc != NULL && mc != NULL);

  /* The pattern length limit is enforced (error 188). */
  CHECK(pcre2_set_max_pattern_length(cc, 3) == 0);
  CHECK(pcre2_compile((PCRE2_SPTR) "abcd", 4, 0, &err, &off, cc) == NULL &&
        err == PCRE2_ERROR_PATTERN_STRING_TOO_LONG && off == 0);
  err = -7;
  CHECK(pcre2_compile((PCRE2_SPTR) "abcd", PCRE2_ZERO_TERMINATED, 0, &err,
                      &off, cc) == NULL &&
        err == PCRE2_ERROR_PATTERN_STRING_TOO_LONG);
  err = -7;
  pcre2_code *re = pcre2_compile((PCRE2_SPTR) "abc", 3, 0, &err, &off, cc);
  CHECK(re != NULL && err == 100);
  pcre2_code_free(re);

  /* Undefined extra option bits (117); LITERAL with an extra option it does
     not allow (192). */
  CHECK(pcre2_set_compile_extra_options(cc, 0x80000000u) == 0);
  err = -7;
  CHECK(pcre2_compile((PCRE2_SPTR) "a", 1, 0, &err, &off, cc) == NULL &&
        err == PCRE2_ERROR_BAD_OPTIONS);
  CHECK(pcre2_set_compile_extra_options(cc, PCRE2_EXTRA_ALT_BSUX) == 0);
  err = -7;
  CHECK(pcre2_compile((PCRE2_SPTR) "a", 1, PCRE2_LITERAL, &err, &off, cc) ==
            NULL &&
        err == PCRE2_ERROR_BAD_LITERAL_OPTIONS);

  /* Negative: a foreign compile context. */
  err = -7;
  CHECK(pcre2_compile((PCRE2_SPTR) "a", 1, 0, &err, &off,
                      (pcre2_compile_context *)(void *)mc) == NULL &&
        err == PCRE2_ERROR_BADMAGIC && off == 0);

  pcre2_compile_context_free(cc);
  pcre2_match_context_free(mc);
}

/* The recursion guard before an error libpcre2 finds in its compile pass
   (#1757): it is called for the pattern (depth 0) and each group compiled
   before the error, so a refusal among them is error 133 at offset 0.
   Errors of the parse pass come before any call. The guard refuses
   depth >= limit, or only depth == limit when exact. */
struct refusal {
  uint32_t limit;
  int exact;
};

static int refuse_at(uint32_t depth, void *data) {
  const struct refusal *r = data;
  return r->exact ? depth == r->limit : depth >= r->limit;
}

static int compile_guarded(const char *pattern, uint32_t limit, int exact,
                           PCRE2_SIZE *off) {
  int err = -7;
  struct refusal r = {limit, exact};
  pcre2_compile_context *cc = pcre2_compile_context_create(NULL);
  pcre2_set_compile_recursion_guard(cc, refuse_at, &r);
  pcre2_code *re = pcre2_compile((PCRE2_SPTR)pattern, PCRE2_ZERO_TERMINATED, 0,
                                 &err, off, cc);
  if (re != NULL) err = 0;
  pcre2_code_free(re);
  pcre2_compile_context_free(cc);
  return err;
}

static void guard_before_compile_errors(void) {
  static const struct {
    const char *pattern;
    uint32_t limit;
    int exact;
    int err;
    PCRE2_SIZE off;
  } rows[] = {
      {"\\8", 0, 0, 133, 0},
      {"\\8", 1, 0, 115, 2},
      {"(?<=a\\Kb)c", 1, 0, 133, 0},
      {"(?<=a\\Kb)c", 2, 0, 199, 10},
      {"(a)\\3", 1, 0, 133, 0},
      {"(a)\\3", 2, 0, 115, 5},
      {"(?:(a)|\\2)", 2, 0, 133, 0},
      {"(?<=(?<=a\\Kb))c", 2, 0, 133, 0},
      {"(a)(?3)", 1, 0, 133, 0},
      {"(?&n)", 0, 0, 133, 0},
      {"(?(1)a|b)", 0, 0, 133, 0},
      {"(?(1)a|b)", 1, 0, 115, 2},
      {"(a)(?(R99999)a)", 1, 0, 133, 0},
      {"(a)(?(1)a|b|c)", 1, 0, 133, 0},
      {"(a)(?(DEFINE)a|b)", 2, 0, 154, 6},
      {"(a)\\g{-2}", 0, 0, 115, 5},
      {"(a)(?<=a+)", 0, 0, 125, 3},
      {"abc", 0, 0, 133, 0},
      /* A scan-substring group is compiled before its list is checked;
         (?!) with no quantifier is (*FAIL), no group; an atomic script
         run is two groups. */
      {"(*scs:(3)b)", 1, 1, 133, 0},
      {"(?!)\\8", 1, 1, 115, 6},
      {"(?!)+\\8", 1, 1, 133, 0},
      {"(?(?!)a)\\8", 2, 1, 115, 10},
      {"(*asr:\\8)", 2, 1, 133, 0},
      {"(*asr:(a)\\8)", 3, 1, 133, 0},
      {"(*sr:(a)\\8)", 3, 1, 115, 10},
      /* The same counting for a pattern that compiles (#1761). */
      {"(?!)", 1, 1, 0, 0},
      {"((?!))", 2, 1, 0, 0},
      {"(?!)+", 1, 1, 133, 0},
      {"(*asr:(a))", 3, 1, 133, 0},
      {"((a)){0}b", 2, 1, 133, 0},
      /* A negative lookahead is (*FAIL) when its body is empty to
         upstream: nothing but option settings that change no option,
         white space or comments. */
      {"(?!(?i))", 1, 1, 133, 0},
      {"(?!(?i))\\8", 1, 1, 133, 0},
      {"(?i)(?!(?i))", 1, 1, 0, 0},
      {"(?i)(?!(?i))\\8", 1, 1, 115, 14},
      {"(?!(?i)(?s))", 1, 1, 133, 0},
      {"(?!(?-i))", 1, 1, 0, 0},
      {"(?!(?-i))\\8", 1, 1, 115, 11},
      {"(?i)(?!(?-i))", 1, 1, 133, 0},
      {"(?x)(?! )", 1, 1, 0, 0},
      {"(?x)(?! )\\8", 1, 1, 115, 11},
      {"(?!(?#c))", 1, 1, 0, 0},
      {"(?!(?#c))\\8", 1, 1, 115, 11},
  };
  for (size_t i = 0; i < sizeof rows / sizeof *rows; i++) {
    PCRE2_SIZE off = 99;
    int err = compile_guarded(rows[i].pattern, rows[i].limit, rows[i].exact,
                              &off);
    if (err != rows[i].err || off != rows[i].off)
      printf("     %s limit %u exact %d: %d @%zu\n", rows[i].pattern,
             (unsigned)rows[i].limit, rows[i].exact, err, (size_t)off);
    CHECK(err == rows[i].err && off == rows[i].off);
  }
}

/* A guard that records the depths it is asked about (ABI-049): cg-pcre2
   asks once per group; libpcre2 asks again in its real pass, except after
   an error of its length pass, where the two agree. */
struct record {
  char depths[64];
  size_t len;
};

static int record_depth(uint32_t depth, void *data) {
  struct record *r = data;
  if (r->len + 3 < sizeof r->depths)
    r->len += (size_t)snprintf(r->depths + r->len, sizeof r->depths - r->len,
                               r->len ? " %u" : "%u", (unsigned)depth);
  return 0;
}

static void guard_records_its_calls(void) {
  static const struct {
    const char *pattern;
    const char *depths;
    int err;
  } rows[] = {
#ifdef UPSTREAM
      {"(a)((b))(c)", "0 1 1 2 1 0 1 1 2 1", 0},
      {"(a)(?(1)a|b|c)", "0 1 1 0 1 1", 127},
      /* (?!) is (*FAIL), no group; an atomic script run is two; a {0}
         item's groups are compiled (#1761). */
      {"((?!))", "0 1 0 1", 0},
      {"(*asr:(a))", "0 1 2 3 0 1 2 3", 0},
      {"((a)){0}b", "0 1 2 0 1 2", 0},
#else
      {"(a)((b))(c)", "0 1 1 2 1", 0},
      {"(a)(?(1)a|b|c)", "0 1 1", 127},
      {"((?!))", "0 1", 0},
      {"(*asr:(a))", "0 1 2 3", 0},
      {"((a)){0}b", "0 1 2", 0},
#endif
      {"(a)((b))\\9(c)", "0 1 1 2", 115},
  };
  for (size_t i = 0; i < sizeof rows / sizeof *rows; i++) {
    struct record r = {"", 0};
    int err = -7;
    PCRE2_SIZE off;
    pcre2_compile_context *cc = pcre2_compile_context_create(NULL);
    pcre2_set_compile_recursion_guard(cc, record_depth, &r);
    pcre2_code *re = pcre2_compile((PCRE2_SPTR)rows[i].pattern,
                                   PCRE2_ZERO_TERMINATED, 0, &err, &off, cc);
    if (re != NULL) err = 0;
    pcre2_code_free(re);
    pcre2_compile_context_free(cc);
    if (err != rows[i].err || strcmp(r.depths, rows[i].depths) != 0)
      printf("     %s: %d, asked %s\n", rows[i].pattern, err, r.depths);
    CHECK(err == rows[i].err && strcmp(r.depths, rows[i].depths) == 0);
  }
}

/* PCRE2_INFO_SIZE is the same with a guard and without one, also for a
   {0} item that only a guarded compile compiles (ABI-049, ABI-007). */
static void guard_keeps_info_size(void) {
  static const char *const patterns[] = {"x((a)){0}b", "x(?:a|bc){0}y"};
  for (size_t i = 0; i < sizeof patterns / sizeof *patterns; i++) {
    struct record r = {"", 0};
    int err;
    PCRE2_SIZE off, plain = 0, guarded = 1;
    pcre2_compile_context *cc = pcre2_compile_context_create(NULL);
    pcre2_set_compile_recursion_guard(cc, record_depth, &r);
    pcre2_code *a = pcre2_compile((PCRE2_SPTR)patterns[i],
                                  PCRE2_ZERO_TERMINATED, 0, &err, &off, NULL);
    pcre2_code *b = pcre2_compile((PCRE2_SPTR)patterns[i],
                                  PCRE2_ZERO_TERMINATED, 0, &err, &off, cc);
    CHECK(a != NULL && b != NULL);
    if (a != NULL && b != NULL) {
      CHECK(pcre2_pattern_info(a, PCRE2_INFO_SIZE, &plain) == 0);
      CHECK(pcre2_pattern_info(b, PCRE2_INFO_SIZE, &guarded) == 0);
      if (plain != guarded)
        printf("     %s: size %zu, guarded %zu\n", patterns[i], (size_t)plain,
               (size_t)guarded);
      CHECK(plain == guarded);
    }
    pcre2_code_free(a);
    pcre2_code_free(b);
    pcre2_compile_context_free(cc);
  }
}

static void allocator(void) {
  memset(&counts, 0, sizeof counts);
  pcre2_general_context *gc =
      pcre2_general_context_create(count_malloc, count_free, &counts);
  CHECK(gc != NULL && counts.mallocs == 1);

  pcre2_general_context *gc2 = pcre2_general_context_copy(gc);
  pcre2_compile_context *cc = pcre2_compile_context_create(gc);
  pcre2_compile_context *cc2 = pcre2_compile_context_copy(cc);
  pcre2_match_context *mc = pcre2_match_context_create(gc2);
  pcre2_match_context *mc2 = pcre2_match_context_copy(mc);
  pcre2_match_data *md = pcre2_match_data_create(4, gc);
  CHECK(gc2 != NULL && cc != NULL && cc2 != NULL);
  CHECK(mc != NULL && mc2 != NULL && md != NULL);
  CHECK(counts.mallocs == 7 && counts.frees == 0);
  CHECK(pcre2_get_ovector_count(md) == 4);

  /* A compile that fails allocates no code block; one that succeeds
     allocates its block from the compile context's allocator, and
     pcre2_code_free returns it there. */
  int err;
  PCRE2_SIZE off;
  CHECK(pcre2_compile((PCRE2_SPTR) "a(", 2, 0, &err, &off, cc) == NULL);
  CHECK(counts.mallocs == 7);
  pcre2_code *re = pcre2_compile((PCRE2_SPTR) "a", 1, 0, &err, &off, cc);
  CHECK(re != NULL && counts.mallocs == 8);
  pcre2_code_free(re);
  CHECK(counts.frees == 1);

  /* Contexts keep the allocator after their general context is freed. */
  pcre2_general_context_free(gc);
  pcre2_general_context_free(gc2);
  pcre2_compile_context_free(cc);
  pcre2_compile_context_free(cc2);
  pcre2_match_context_free(mc);
  pcre2_match_context_free(mc2);
  pcre2_match_data_free(md);
  CHECK(counts.mallocs == 8 && counts.frees == 8);

  /* Negative: a failing allocator gives NULL from every create. */
  gc = pcre2_general_context_create(count_malloc, count_free, &counts);
  CHECK(gc != NULL);
  counts.fail = 1;
  CHECK(pcre2_general_context_create(count_malloc, count_free, &counts) ==
        NULL);
  CHECK(pcre2_general_context_copy(gc) == NULL);
  CHECK(pcre2_compile_context_create(gc) == NULL);
  CHECK(pcre2_match_context_create(gc) == NULL);
  CHECK(pcre2_match_data_create(1, gc) == NULL);
  counts.fail = 0;
  pcre2_general_context_free(gc);
  CHECK(counts.mallocs == counts.frees);
  CHECK(counts.bad_data == 0);

  /* A malloc with libc's free (NULL), as upstream allows. */
  gc = pcre2_general_context_create(count_malloc, NULL, &counts);
  CHECK(gc != NULL);
  pcre2_general_context_free(gc);
}

int main(void) {
  lifecycle();
  setters();
  compile_reads_context();
  guard_before_compile_errors();
  guard_records_its_calls();
  guard_keeps_info_size();
  allocator();
  (void)guard_calls;
  return report();
}
