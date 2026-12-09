/* tests/robustness/limits.c: each limit libpcre2 enforces, at its
boundary (the largest input it accepts, and one more) and far past it
(gate 11; tests/robustness/README.md). Every case prints the error code
and offset, or the match's return code, and run.sh compares the lines
with libpcre2's. Far past a limit the process must neither run out of
stack nor memory: the cases run on the default 8 MiB main thread stack.

The match, depth and heap limits count different things in cg-pcre2
(ABI-004), so their exact boundaries are not compared here; their cases
sit well inside or well past them. ABI-013 and ABI-021 let some patterns
answer where libpcre2 trips a limit; the cases use patterns that neither
the linear engine nor memoization takes (a backreference). */

#include "robust.h"

#include <stdint.h>
#include <stdlib.h>

static char *buf;
static size_t cap;

/* Builds REPEAT copies of OPEN, then MID, then REPEAT copies of CLOSE. */
static const char *nest(const char *open, const char *mid, const char *close, long repeat) {
  size_t need = (strlen(open) + strlen(close)) * (size_t)repeat + strlen(mid) + 1;
  if (need > cap) {
    buf = realloc(buf, need);
    cap = need;
    if (buf == NULL) exit(2);
  }
  size_t n = 0;
  for (long i = 0; i < repeat; i++) n += (size_t)sprintf(buf + n, "%s", open);
  n += (size_t)sprintf(buf + n, "%s", mid);
  for (long i = 0; i < repeat; i++) n += (size_t)sprintf(buf + n, "%s", close);
  return buf;
}

static char *subject(char c, size_t n) {
  char *s = malloc(n + 1);
  if (s == NULL) exit(2);
  memset(s, c, n);
  s[n] = 0;
  return s;
}

/* Compiles PAT and prints "ok" or the error and its offset. With SUBJ,
   also matches it and prints the return code and the first pair. */
static void compile_case(const char *name, const char *pat, uint32_t opts,
                         pcre2_compile_context *cc, const char *subj, size_t slen,
                         pcre2_match_context *mc) {
  int err = 0;
  PCRE2_SIZE off = 0;
  pcre2_code *re = pcre2_compile((PCRE2_SPTR)pat, PCRE2_ZERO_TERMINATED, opts, &err, &off, cc);
  if (re == NULL) {
    printf("%s: error %d at %zu\n", name, err, (size_t)off);
    return;
  }
  if (subj == NULL) {
    printf("%s: ok\n", name);
  } else {
    pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
    int rc = pcre2_match(re, (PCRE2_SPTR)subj, slen, 0, 0, md, mc);
    PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
    if (rc > 0)
      printf("%s: ok, match %d at %zu..%zu\n", name, rc, (size_t)ov[0], (size_t)ov[1]);
    else
      printf("%s: ok, match %d\n", name, rc);
    pcre2_match_data_free(md);
  }
  pcre2_code_free(re);
}

/* A compile libpcre2 refuses with error 120 because its bytecode outgrows
   the link size, which cg-pcre2 does not have (ABI-007): either answer
   prints the same line, and the library's own goes to stderr. */
static void size_case(const char *name, const char *pat, uint32_t opts) {
  int err = 0;
  PCRE2_SIZE off = 0;
  pcre2_code *re = pcre2_compile((PCRE2_SPTR)pat, PCRE2_ZERO_TERMINATED, opts, &err, &off, NULL);
  if (re != NULL || err == PCRE2_ERROR_PATTERN_TOO_LARGE) {
    printf("%s: ok or error 120 (ABI-007)\n", name);
    fprintf(stderr, "%s: %s\n", name, re != NULL ? "ok" : "error 120");
  } else {
    printf("%s: error %d at %zu\n", name, err, (size_t)off);
  }
  pcre2_code_free(re);
}

/* Each kind of group, nested to the default parens_nest_limit (250) and
   one past it, and far past it. The named groups share one name, so
   they need PCRE2_DUPNAMES to reach the nest limit (error 143 first). */
static void nesting(void) {
  static const struct {
    const char *name, *open, *close;
    uint32_t opts;
  } g[] = {
      {"capture", "(", ")", 0},
      {"non-capture", "(?:", ")", 0},
      {"lookahead", "(?=", ")", 0},
      {"negative lookahead", "(?!", ")b|", 0},
      {"lookbehind", "(?<=", ")", 0},
      {"atomic", "(?>", ")", 0},
      {"optional atomic", "(?>", ")?", 0},
      {"repeated non-capture", "(?:", ")*", 0},
      {"branch reset", "(?|", ")", 0},
      {"option setting", "(?i:", ")", 0},
      {"extended", "(?x:", ")", 0},
      {"dup names", "(?J:", ")", 0},
      {"named", "(?<n>", ")", PCRE2_DUPNAMES},
      {"conditional", "(?(?=a)", ")", 0},
      {"script run", "(*sr:", ")", 0},
      {"non-atomic lookahead", "(*napla:", ")", 0},
  };
  char name[96];
  for (size_t i = 0; i < sizeof g / sizeof g[0]; i++) {
    static const long depths[] = {250, 251, 10000};
    for (size_t d = 0; d < 3; d++) {
      snprintf(name, sizeof name, "nest %s x%ld", g[i].name, depths[d]);
      compile_case(name, nest(g[i].open, "a", g[i].close, depths[d]), g[i].opts, NULL, "xa", 2,
                   NULL);
    }
  }
  /* A set limit, and far past it with 1,000,000 open parentheses. */
  pcre2_compile_context *cc = pcre2_compile_context_create(NULL);
  pcre2_set_parens_nest_limit(cc, 20);
  compile_case("nest limit 20 x20", nest("(", "a", ")", 20), 0, cc, "a", 1, NULL);
  compile_case("nest limit 20 x21", nest("(", "a", ")", 21), 0, cc, "a", 1, NULL);
  pcre2_set_parens_nest_limit(cc, 0);
  compile_case("nest limit 0 x0", "a", 0, cc, "a", 1, NULL);
  compile_case("nest limit 0 x1", "(a)", 0, cc, "a", 1, NULL);
  /* Under a raised limit libpcre2 refuses deep nesting with errors of its
     own workspace (184, 186), or at 100,000 deep a wrong 122 (#1657),
     where cg-pcre2 must compile and match it (ABI-052). Both must answer
     without running out of stack. */
  pcre2_set_parens_nest_limit(cc, 1000000);
  static const struct {
    const char *name, *open, *close;
    long depth;
    int e122; /* libpcre2 may also answer 122 */
    const char *subj; /* matched at 1..2 ("xa") or 0..1 ("a") */
  } r[] = {
      {"capture", "(", ")", 10000, 0, "xa"},
      {"non-capture", "(?:", ")", 1000, 0, "xa"},
      {"optional atomic", "(?>", ")?", 10000, 0, "a"},
      {"optional atomic", "(?>", ")?", 100000, 1, "a"},
  };
  int cg = is_cg_pcre2();
  for (size_t i = 0; i < sizeof r / sizeof r[0]; i++) {
    int err = 0;
    PCRE2_SIZE off = 0;
    pcre2_code *re = pcre2_compile((PCRE2_SPTR)nest(r[i].open, "a", r[i].close, r[i].depth),
                                   PCRE2_ZERO_TERMINATED, 0, &err, &off, cc);
    snprintf(name, sizeof name, "nest limit 1000000, %s x%ld", r[i].name, r[i].depth);
    int known = err == 184 || err == 186 || (err == 122 && r[i].e122);
    if (re != NULL) {
      pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
      size_t n = strlen(r[i].subj);
      int rc = pcre2_match(re, (PCRE2_SPTR)r[i].subj, n, 0, 0, md, NULL);
      PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
      if (rc <= 0 || ov[0] != n - 1 || ov[1] != n) FAIL("%s: match %d", name, rc);
      fprintf(stderr, "%s: ok, match %d at %zu..%zu\n", name, rc, rc > 0 ? (size_t)ov[0] : 0,
              rc > 0 ? (size_t)ov[1] : 0);
      pcre2_match_data_free(md);
    } else {
      if (cg) FAIL("%s: error %d at %zu, where cg-pcre2 compiles it (ABI-052)", name, err,
                   (size_t)off);
      fprintf(stderr, "%s: error %d at %zu\n", name, err, (size_t)off);
    }
    if (re != NULL || (!cg && known))
      printf("%s: ok, or libpcre2's error 184 or 186%s\n", name, r[i].e122 ? " or 122" : "");
    else
      printf("%s: error %d at %zu\n", name, err, (size_t)off);
    pcre2_code_free(re);
  }
  pcre2_compile_context_free(cc);
  compile_case("nest x1000000 unclosed", nest("(", "a", "", 1000000), 0, NULL, NULL, 0, NULL);
  compile_case("nest x1000000 closed", nest("(?:", "a", ")", 1000000), 0, NULL, NULL, 0, NULL);
  size_case("class nest x1000000", nest("[", "a", "]", 1000000), 0);
  compile_case("extended class nest x251", nest("[", "a", "]", 251), PCRE2_ALT_EXTENDED_CLASS,
               NULL, NULL, 0, NULL);
  compile_case("extended class nest x1000000", nest("[", "a", "]", 1000000),
               PCRE2_ALT_EXTENDED_CLASS, NULL, NULL, 0, NULL);
}

/* The pattern and compiled-length limits. */
static void lengths(void) {
  pcre2_compile_context *cc = pcre2_compile_context_create(NULL);
  char *p = subject('a', 1000);
  pcre2_set_max_pattern_length(cc, 1000);
  compile_case("max_pattern_length 1000, length 1000", p, 0, cc, NULL, 0, NULL);
  pcre2_set_max_pattern_length(cc, 999);
  compile_case("max_pattern_length 999, length 1000", p, 0, cc, NULL, 0, NULL);
  pcre2_set_max_pattern_length(cc, 0);
  compile_case("max_pattern_length 0, length 0", "", 0, cc, NULL, 0, NULL);
  compile_case("max_pattern_length 0, length 1", "a", 0, cc, NULL, 0, NULL);
  pcre2_set_max_pattern_length(cc, PCRE2_UNSET);
  pcre2_set_max_pattern_compiled_length(cc, 10);
  compile_case("max_pattern_compiled_length 10", p, 0, cc, NULL, 0, NULL);
  pcre2_set_max_pattern_compiled_length(cc, 1000000);
  compile_case("max_pattern_compiled_length 1000000", p, 0, cc, NULL, 0, NULL);
  pcre2_compile_context_free(cc);
  free(p);

  /* A 16 MiB pattern of literals. */
  p = subject('a', 16 << 20);
  size_case("pattern 16 MiB", p, 0);
  free(p);
}

/* Counts and sizes the syntax bounds. */
static void syntax(void) {
  char p[512];
  compile_case("quantifier 65535", "a{65535}", 0, NULL, NULL, 0, NULL);
  compile_case("quantifier 65536", "a{65536}", 0, NULL, NULL, 0, NULL);
  compile_case("quantifier 0,65535", "a{0,65535}", 0, NULL, NULL, 0, NULL);
  compile_case("quantifier 0,65536", "a{0,65536}", 0, NULL, NULL, 0, NULL);
  compile_case("quantifier 4294967296", "a{4294967296}", 0, NULL, NULL, 0, NULL);
  compile_case("lookbehind 65535", "(?<=a{65535})b", 0, NULL, NULL, 0, NULL);
  compile_case("lookbehind 65536", "(?<=a{65535}a)b", 0, NULL, NULL, 0, NULL);
  compile_case("varlookbehind 255", "(?<=a{1,255})b", 0, NULL, "ab", 2, NULL);
  compile_case("varlookbehind 256", "(?<=a{1,256})b", 0, NULL, "ab", 2, NULL);
  pcre2_compile_context *cc = pcre2_compile_context_create(NULL);
  pcre2_set_max_varlookbehind(cc, 10);
  compile_case("max_varlookbehind 10, 10", "(?<=a{1,10})b", 0, cc, "ab", 2, NULL);
  compile_case("max_varlookbehind 10, 11", "(?<=a{1,11})b", 0, cc, "ab", 2, NULL);
  compile_case("max_varlookbehind 10, x|yy", "(?<=x{1,5}|y{1,6})b", 0, cc, "yb", 2, NULL);
  pcre2_compile_context_free(cc);

  memset(p, 'n', 128);
  p[128] = 0;
  char pat[600];
  snprintf(pat, sizeof pat, "(?<%s>a)", p);
  compile_case("group name 128", pat, 0, NULL, "a", 1, NULL);
  snprintf(pat, sizeof pat, "(?<%sn>a)", p);
  compile_case("group name 129", pat, 0, NULL, "a", 1, NULL);
  memset(p, 'm', 255);
  p[255] = 0;
  snprintf(pat, sizeof pat, "(*MARK:%s)a", p);
  compile_case("mark 255", pat, 0, NULL, "a", 1, NULL);
  snprintf(pat, sizeof pat, "(*MARK:%sm)a", p);
  compile_case("mark 256", pat, 0, NULL, "a", 1, NULL);
  compile_case("callout 255", "(?C255)a", 0, NULL, "a", 1, NULL);
  compile_case("callout 256", "(?C256)a", 0, NULL, "a", 1, NULL);
  compile_case("LIMIT_MATCH 4294967295", "(*LIMIT_MATCH=4294967295)a", 0, NULL, "a", 1, NULL);
  compile_case("LIMIT_MATCH 4294967296", "(*LIMIT_MATCH=4294967296)a", 0, NULL, "a", 1, NULL);
  compile_case("LIMIT_HEAP 4294967296", "(*LIMIT_HEAP=4294967296)a", 0, NULL, "a", 1, NULL);
  compile_case("backreference 65535", "(a)\\g{65535}", 0, NULL, NULL, 0, NULL);
  compile_case("octal 777", "\\o{777}", 0, NULL, NULL, 0, NULL);
  compile_case("hex 100", "\\x{100}", 0, NULL, NULL, 0, NULL);
  compile_case("utf hex 10ffff", "\\x{10ffff}", PCRE2_UTF, NULL, NULL, 0, NULL);
  compile_case("utf hex 110000", "\\x{110000}", PCRE2_UTF, NULL, NULL, 0, NULL);

  /* 65535 capture groups, and one more. */
  size_t n = 65536 * 2 + 1;
  char *g = malloc(n);
  if (g == NULL) exit(2);
  for (size_t i = 0; i < 65535; i++) memcpy(g + 2 * i, "()", 2);
  g[2 * 65535] = 0;
  size_case("groups 65535", g, 0);
  memcpy(g + 2 * 65535, "()", 3);
  compile_case("groups 65536", g, 0, NULL, "x", 1, NULL);
  free(g);

  /* 10000 named groups, and one more. */
  n = 10001 * 16 + 1;
  g = malloc(n);
  if (g == NULL) exit(2);
  size_t at = 0;
  for (int i = 0; i < 10000; i++) at += (size_t)sprintf(g + at, "(?<n%d>)", i);
  size_case("names 10000", g, 0);
  sprintf(g + at, "(?<n10000>)");
  compile_case("names 10001", g, 0, NULL, "x", 1, NULL);
  free(g);
}

/* The match, depth and heap limits, well inside and well past, and
   offset_limit at its boundary. */
static void match_limits(void) {
  char *s = subject('a', 30);
  s[29] = 'b';
  pcre2_match_context *mc = pcre2_match_context_create(NULL);
  /* A backreference keeps the linear engine and memoization off. */
  const char *bt = "^(a+)+\\1$";
  compile_case("match default, backtracking", bt, 0, NULL, s, 30, NULL);
  pcre2_set_match_limit(mc, 1000);
  compile_case("match_limit 1000, backtracking", bt, 0, NULL, s, 30, mc);
  pcre2_set_match_limit(mc, 0);
  compile_case("match_limit 0", "a", 0, NULL, "a", 1, mc);
  pcre2_set_match_limit(mc, 10000000);
  compile_case("LIMIT_MATCH=1000 in the pattern", "(*LIMIT_MATCH=1000)^(a+)+\\1$", 0, NULL, s,
               30, NULL);
  free(s);

  /* A recursion 100,000 deep: libpcre2's frames are on the heap, so it
     matches with the default limits, and so must cg-pcre2. */
  s = malloc(200001);
  memset(s, 'a', 100000);
  memset(s + 100000, 'b', 100000);
  s[200000] = 0;
  const char *rec = "^(a(?1)?b)$";
  compile_case("recursion 100000 deep", rec, 0, NULL, s, 200000, NULL);
  pcre2_set_depth_limit(mc, 1000);
  compile_case("depth_limit 1000, recursion 100000 deep", rec, 0, NULL, s, 200000, mc);
  pcre2_set_depth_limit(mc, 10000000);
  pcre2_set_heap_limit(mc, 1000);
  compile_case("heap_limit 1000 KiB, recursion 100000 deep", rec, 0, NULL, s, 200000, mc);
  pcre2_set_heap_limit(mc, 0);
  compile_case("heap_limit 0, recursion 100000 deep", rec, 0, NULL, s, 200000, mc);
  pcre2_set_heap_limit(mc, 20000000);
  free(s);

  /* A group repeated over a 1,000,000-character subject. */
  s = subject('a', 1000000);
  compile_case("group repeat over 1000000", "^(?:(a)|b)*$", 0, NULL, s, 1000000, NULL);
  compile_case("lazy group repeat over 1000000", "^(?:(a)|b)*?$", 0, NULL, s, 1000000, NULL);
  free(s);

  /* offset_limit, with and without PCRE2_USE_OFFSET_LIMIT. */
  pcre2_set_offset_limit(mc, 4);
  compile_case("offset_limit 4, match at 4", "b", PCRE2_USE_OFFSET_LIMIT, NULL, "aaaab", 5, mc);
  pcre2_set_offset_limit(mc, 3);
  compile_case("offset_limit 3, match at 4", "b", PCRE2_USE_OFFSET_LIMIT, NULL, "aaaab", 5, mc);
  compile_case("offset_limit without USE_OFFSET_LIMIT", "b", 0, NULL, "aaaab", 5, mc);
  pcre2_match_context_free(mc);
}

/* pcre2_dfa_match's workspace and depth limit. */
static void dfa_limits(void) {
  int err;
  PCRE2_SIZE off;
  pcre2_code *re = pcre2_compile((PCRE2_SPTR) "^(a(?1)?b)$", PCRE2_ZERO_TERMINATED, 0, &err,
                                 &off, NULL);
  pcre2_match_data *md = pcre2_match_data_create(10, NULL);
  pcre2_match_context *mc = pcre2_match_context_create(NULL);
  char *s = malloc(20001);
  memset(s, 'a', 10000);
  memset(s + 10000, 'b', 10000);
  s[20000] = 0;
  static int ws[1000];
  int rc = pcre2_dfa_match(re, (PCRE2_SPTR)s, 20000, 0, 0, md, NULL, ws, 1000);
  printf("dfa recursion 10000 deep: %d\n", rc);
  pcre2_set_depth_limit(mc, 100);
  rc = pcre2_dfa_match(re, (PCRE2_SPTR)s, 20000, 0, 0, md, mc, ws, 1000);
  printf("dfa depth_limit 100, recursion 10000 deep: %d\n", rc);
  rc = pcre2_dfa_match(re, (PCRE2_SPTR) "ab", 2, 0, 0, md, NULL, ws, 19);
  printf("dfa workspace 19: %d\n", rc);
  free(s);
  pcre2_match_context_free(mc);
  pcre2_match_data_free(md);
  pcre2_code_free(re);
}

/* Output buffers: each at the exact size and one short. */
static void outputs(void) {
  int err;
  PCRE2_SIZE off;
  pcre2_code *re = pcre2_compile((PCRE2_SPTR) "(b+)", PCRE2_ZERO_TERMINATED, 0, &err, &off,
                                 NULL);
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  PCRE2_UCHAR out[64];
  /* "abbbc" with each b run doubled: "a" "bbbbbb" "c" and the NUL. */
  const uint32_t o = PCRE2_SUBSTITUTE_GLOBAL;
  for (PCRE2_SIZE len = 9; len >= 7; len--) {
    PCRE2_SIZE olen = len;
    memset(out, 'Z', sizeof out);
    int rc = pcre2_substitute(re, (PCRE2_SPTR) "abbbc", 5, 0, o | PCRE2_SUBSTITUTE_OVERFLOW_LENGTH,
                              md, NULL, (PCRE2_SPTR) "$1$1", 4, out, &olen);
    printf("substitute into %zu: %d, length %zu, \"%.*s\"\n", (size_t)len, rc, (size_t)olen,
           rc >= 0 ? (int)olen : 0, (char *)out);
    olen = len;
    rc = pcre2_substitute(re, (PCRE2_SPTR) "abbbc", 5, 0, o, md, NULL, (PCRE2_SPTR) "$1$1", 4,
                          out, &olen);
    printf("substitute into %zu without OVERFLOW_LENGTH: %d, length %zu\n", (size_t)len, rc,
           (size_t)olen);
  }
  /* A 1 MiB subject whose every unit becomes 64. */
  pcre2_code *each = pcre2_compile((PCRE2_SPTR) "a", 1, 0, &err, &off, NULL);
  size_t big = 1 << 20;
  char *s = subject('a', big);
  char rep[65];
  memset(rep, 'r', 64);
  rep[64] = 0;
  PCRE2_SIZE olen = 0;
  int rc = pcre2_substitute(each, (PCRE2_SPTR)s, big, 0, o | PCRE2_SUBSTITUTE_OVERFLOW_LENGTH,
                            NULL, NULL, (PCRE2_SPTR)rep, 64, NULL, &olen);
  printf("substitute 1 MiB x64, length only: %d, length %zu\n", rc, (size_t)olen);
  PCRE2_UCHAR *dst = malloc(olen);
  PCRE2_SIZE dlen = olen;
  rc = pcre2_substitute(each, (PCRE2_SPTR)s, big, 0, o, NULL, NULL, (PCRE2_SPTR)rep, 64, dst,
                        &dlen);
  printf("substitute 1 MiB x64: %d, length %zu\n", rc, (size_t)dlen);
  free(dst);
  free(s);
  pcre2_code_free(each);

  /* pcre2_substring_copy_bynumber: "bbb" needs 4 units. */
  pcre2_match(re, (PCRE2_SPTR) "abbbc", 5, 0, 0, md, NULL);
  for (PCRE2_SIZE len = 5; len >= 3; len--) {
    PCRE2_SIZE blen = len;
    memset(out, 'Z', sizeof out);
    rc = pcre2_substring_copy_bynumber(md, 1, out, &blen);
    printf("substring_copy into %zu: %d, length %zu, untouched %d\n", (size_t)len, rc,
           (size_t)blen, out[0] == 'Z');
  }

  /* pcre2_get_error_message: the text and its NUL, and one short. */
  const char *text = "missing closing parenthesis";
  size_t tl = strlen(text);
  for (size_t len = tl + 1; len + 1 >= tl; len--) {
    memset(out, 'Z', sizeof out);
    rc = pcre2_get_error_message(114, out, len);
    printf("error message into %zu: %d \"%s\"\n", len, rc, (char *)out);
  }
  printf("error message into 0: %d\n", pcre2_get_error_message(114, out, 0));
  pcre2_match_data_free(md);
  pcre2_code_free(re);
}

int main(void) {
  say_library();
  setvbuf(stdout, NULL, _IOLBF, 0);
  nesting();
  lengths();
  syntax();
  match_limits();
  dfa_limits();
  outputs();
  free(buf);
  return report();
}
