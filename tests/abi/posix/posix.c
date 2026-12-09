/* tests/abi/posix/posix.c: libpcre2-posix.so.3 through include/pcre2posix.h
(ci/abi.sh, linked with -lpcre2-posix -lpcre2-8; design 4.8). Every compile
and match flag, re_nsub, REG_STARTEND bounds, REG_NOSUB, every regerror text
with truncation into a short and a zero-size buffer, regfree then regcomp on
the same regex_t, and the negative cases: upstream's REG_* codes for pattern
errors with re_erroffset, invalid UTF, nmatch 0 and NULL pmatch, a freed or
zeroed regex_t, and the bounds cg-pcre2 refuses. Panics are tested in Rust
(src/posix.rs), as C cannot provoke one. Every check prints a line; the exit
status is the number of failures. */

#include <pcre2posix.h>

#include <stdio.h>
#include <string.h>

#include "../check.h"

/* Compiles `pat` with `cflags` and matches `subject` with `eflags`: returns
the regexec result (or 100 + the regcomp error) and fills m[0..1]. */
static int run(const char *pat, int cflags, const char *subject, int eflags,
               regmatch_t *m) {
  regex_t re;
  int rc = regcomp(&re, pat, cflags);
  if (rc != 0) return 100 + rc;
  rc = regexec(&re, subject, 2, m, eflags);
  regfree(&re);
  return rc;
}

#define AT(m, s, e) ((m).rm_so == (s) && (m).rm_eo == (e))

static void compile_flags(void) {
  regmatch_t m[2];

  CHECK(REG_EXTENDED == 0);
  CHECK(run("abc", 0, "xABC", 0, m) == REG_NOMATCH);
  CHECK(run("abc", REG_ICASE, "xABC", 0, m) == 0 && AT(m[0], 1, 4));
  CHECK(run("^b", 0, "a\nb", 0, m) == REG_NOMATCH);
  CHECK(run("^b", REG_NEWLINE, "a\nb", 0, m) == 0 && AT(m[0], 2, 3));
  CHECK(run("a.b", 0, "a\nb", 0, m) == REG_NOMATCH);
  CHECK(run("a.b", REG_DOTALL, "a\nb", 0, m) == 0 && AT(m[0], 0, 3));
  CHECK(run("a.b", REG_NOSPEC, "axb", 0, m) == REG_NOMATCH);
  CHECK(run("(a.b", REG_NOSPEC, "x(a.b", 0, m) == 0 && AT(m[0], 1, 5));
  CHECK(run("^.$", 0, "\xc3\xa9", 0, m) == REG_NOMATCH);
  CHECK(run("^.$", REG_UTF, "\xc3\xa9", 0, m) == 0 && AT(m[0], 0, 2));
  CHECK(run("\\w", REG_UTF, "\xc3\xa9", 0, m) == REG_NOMATCH);
  CHECK(run("\\w", REG_UTF | REG_UCP, "\xc3\xa9", 0, m) == 0 &&
        AT(m[0], 0, 2));
  CHECK(run("a+", 0, "aaa", 0, m) == 0 && AT(m[0], 0, 3));
  CHECK(run("a+", REG_UNGREEDY, "aaa", 0, m) == 0 && AT(m[0], 0, 1));

  /* REG_PEND: the pattern ends at re_endp, NULs included. */
  {
    regex_t re;
    const char pat[] = "a\0b)";
    re.re_endp = pat + 3;
    CHECK(regcomp(&re, pat, REG_PEND) == 0);
    CHECK(regexec(&re, "xa", 1, m, 0) == REG_NOMATCH);
    m[0].rm_so = 0;
    m[0].rm_eo = 4;
    CHECK(regexec(&re, "xa\0b", 1, m, REG_STARTEND) == 0 && AT(m[0], 1, 4));
    regfree(&re);
    re.re_endp = pat;
    CHECK(regcomp(&re, pat, REG_PEND) == 0); /* the empty pattern */
    CHECK(regexec(&re, "zz", 1, m, 0) == 0 && AT(m[0], 0, 0));
    regfree(&re);
  }
}

static void match_flags(void) {
  regmatch_t m[2];

  CHECK(run("^a", 0, "a", REG_NOTBOL, m) == REG_NOMATCH);
  CHECK(run("^a", REG_NEWLINE, "b\na", REG_NOTBOL, m) == 0 && AT(m[0], 2, 3));
  CHECK(run("a$", 0, "a", REG_NOTEOL, m) == REG_NOMATCH);
  CHECK(run("a*", 0, "baa", 0, m) == 0 && AT(m[0], 0, 0));
  CHECK(run("a*", 0, "baa", REG_NOTEMPTY, m) == 0 && AT(m[0], 1, 3));

  /* REG_STARTEND: pmatch[0] bounds the subject, offsets stay relative to
  the string, and ^ and $ apply at the bounds. */
  m[0].rm_so = 2;
  m[0].rm_eo = 5;
  CHECK(run("^abc$", 0, "xxabcxx", REG_STARTEND, m) == 0 && AT(m[0], 2, 5));
  m[0].rm_so = 2;
  m[0].rm_eo = 4;
  CHECK(run("^abc$", 0, "xxabcxx", REG_STARTEND, m) == REG_NOMATCH);
  m[0].rm_so = 3;
  m[0].rm_eo = 3;
  CHECK(run("^$", 0, "xxabc", REG_STARTEND, m) == 0 && AT(m[0], 3, 3));
}

static void groups(void) {
  regex_t re;
  regmatch_t m[5];
  int i;

  CHECK(regcomp(&re, "(a)(b)?(?:c)(d)", 0) == 0);
  CHECK(re.re_nsub == 3);
  CHECK(re.re_erroffset == (size_t)-1);
  for (i = 0; i < 5; i++) m[i].rm_so = m[i].rm_eo = 77;
  CHECK(regexec(&re, "-acd-", 5, m, 0) == 0);
  CHECK(AT(m[0], 1, 4) && AT(m[1], 1, 2) && AT(m[2], -1, -1) &&
        AT(m[3], 3, 4) && AT(m[4], -1, -1));
  /* nmatch smaller than the groups: only nmatch entries are written. */
  for (i = 0; i < 5; i++) m[i].rm_so = m[i].rm_eo = 77;
  CHECK(regexec(&re, "-acd-", 2, m, 0) == 0);
  CHECK(AT(m[0], 1, 4) && AT(m[1], 1, 2) && AT(m[2], 77, 77));
  /* nmatch 0 and a NULL pmatch: a yes/no answer, nothing written. */
  for (i = 0; i < 5; i++) m[i].rm_so = m[i].rm_eo = 77;
  CHECK(regexec(&re, "-acd-", 0, m, 0) == 0 && AT(m[0], 77, 77));
  CHECK(regexec(&re, "-acd-", 5, NULL, 0) == 0);
  CHECK(regexec(&re, "-ab-", 0, NULL, 0) == REG_NOMATCH);

  /* regfree, then regcomp on the same regex_t. */
  regfree(&re);
  CHECK(regcomp(&re, "x(y)", 0) == 0 && re.re_nsub == 1);
  CHECK(regexec(&re, "axy", 2, m, 0) == 0 && AT(m[0], 1, 3) &&
        AT(m[1], 2, 3));
  regfree(&re);

  /* REG_NOSUB: pmatch is never written. */
  CHECK(regcomp(&re, "(b)", REG_NOSUB) == 0 && re.re_nsub == 1);
  m[0].rm_so = m[0].rm_eo = 77;
  CHECK(regexec(&re, "abc", 2, m, 0) == 0 && AT(m[0], 77, 77));
  CHECK(regexec(&re, "xyz", 2, m, 0) == REG_NOMATCH);
  regfree(&re);
}

static const char *const texts[] = {
    "unknown error code", "internal error", "invalid repeat counts in {}",
    "pattern error", "? * + invalid", "unbalanced {}", "unbalanced []",
    "collation error - not relevant", "bad class", "bad escape sequence",
    "empty expression", "unbalanced ()", "bad range inside []",
    "expression too big", "failed to get memory", "bad back reference",
    "bad argument", "match failed", "unknown error code"};

static void errors(void) {
  char buf[64];
  regex_t re;
  int code;
  size_t n;

  for (code = 0; code <= 18; code++) {
    memset(buf, 'Z', sizeof buf);
    n = regerror(code, NULL, buf, sizeof buf);
    if (n != strlen(texts[code]) + 1 || strcmp(buf, texts[code]) != 0) {
      printf("FAIL regerror(%d) = %zu '%s'\n", code, n, buf);
      failures++;
    }
  }
  printf("ok   regerror texts for codes 0..18\n");
  CHECK(regerror(-1, NULL, buf, sizeof buf) == 19);

  /* Truncation: terminated, and the full size still returned. */
  memset(buf, 'Z', sizeof buf);
  CHECK(regerror(REG_NOMATCH, NULL, buf, 4) == 13 &&
        memcmp(buf, "mat\0Z", 5) == 0);
  memset(buf, 'Z', sizeof buf);
  CHECK(regerror(REG_NOMATCH, NULL, buf, 1) == 13 &&
        memcmp(buf, "\0Z", 2) == 0);
  memset(buf, 'Z', sizeof buf);
  CHECK(regerror(REG_NOMATCH, NULL, buf, 0) == 13 && buf[0] == 'Z');
  CHECK(regerror(REG_NOMATCH, NULL, NULL, 0) == 13);

  /* Pattern errors: upstream's REG_* code, the offset in re_erroffset, and
  regerror appends it. */
  CHECK(regcomp(&re, "abc)", 0) == REG_EPAREN && re.re_erroffset == 4);
  CHECK(regerror(REG_EPAREN, &re, buf, sizeof buf) == 26 &&
        strcmp(buf, "unbalanced () at offset 4") == 0);
  memset(buf, 'Z', sizeof buf);
  CHECK(regerror(REG_EPAREN, &re, buf, 18) == 26 &&
        strcmp(buf, "unbalanced () at ") == 0);
  CHECK(regcomp(&re, "a(b", 0) == REG_EPAREN && re.re_erroffset == 3);
  CHECK(regcomp(&re, "[a", 0) == REG_EBRACK && re.re_erroffset == 2);
  CHECK(regcomp(&re, "*a", 0) == REG_BADRPT && re.re_erroffset == 1);
  CHECK(regcomp(&re, "a\\", 0) == REG_EESCAPE && re.re_erroffset == 2);
  CHECK(regcomp(&re, "[z-a]", 0) == REG_ERANGE && re.re_erroffset == 4);
  CHECK(regcomp(&re, "x{5,4}", 0) == REG_BADBR && re.re_erroffset == 5);
  CHECK(regcomp(&re, "(ab\\2)", 0) == REG_ESUBREG && re.re_erroffset == 5);
  CHECK(regcomp(&re, "[[:nope:]]", 0) == REG_ECTYPE);
  CHECK(regcomp(&re, "(?<", 0) == REG_BADPAT);
  CHECK(re.re_pcre2_code == NULL && re.re_match_data == NULL);
  /* After a successful compile the offset is unset: no " at offset". */
  CHECK(regcomp(&re, "a", 0) == 0);
  CHECK(regerror(REG_NOMATCH, &re, buf, sizeof buf) == 13);
  regfree(&re);
  /* A NULL pattern is upstream's "pattern passed as NULL". */
  CHECK(regcomp(&re, NULL, 0) == REG_INVARG);
}

static void negative(void) {
  regex_t re;
  regmatch_t m[2];

  /* Invalid UTF: in the pattern a compile error, in the subject REG_INVARG. */
  CHECK(regcomp(&re, "a\xff", REG_UTF) == REG_BADPAT && re.re_erroffset == 1);
  CHECK(regcomp(&re, "a", REG_UTF) == 0);
  CHECK(regexec(&re, "\xff" "a", 2, m, 0) == REG_INVARG);
  regfree(&re);

  /* A freed regex_t (regfree clears its pointers) and a zeroed one fail
  cleanly; regfree twice is harmless. */
  CHECK(regcomp(&re, "a", 0) == 0);
  regfree(&re);
  CHECK(re.re_pcre2_code == NULL && re.re_match_data == NULL);
  CHECK(regexec(&re, "a", 2, m, 0) == REG_INVARG);
  regfree(&re);
  memset(&re, 0, sizeof re);
  CHECK(regexec(&re, "a", 2, m, 0) == REG_INVARG);
  regfree(&re);

  CHECK(regcomp(&re, "b", 0) == 0);
  CHECK(regexec(&re, NULL, 2, m, 0) == REG_INVARG);
  CHECK(regexec(&re, "abc", 0, NULL, REG_STARTEND) == REG_INVARG);
  /* Bounds cg-pcre2 refuses (upstream reads outside the subject). */
  m[0].rm_so = 3;
  m[0].rm_eo = 1;
  CHECK(regexec(&re, "bbbb", 1, m, REG_STARTEND) == REG_INVARG &&
        AT(m[0], 3, 1));
  m[0].rm_so = -1;
  m[0].rm_eo = 2;
  CHECK(regexec(&re, "bbbb", 1, m, REG_STARTEND) == REG_INVARG);
  CHECK(regexec(&re, "bbbb", (size_t)-1, m, 0) == REG_INVARG);
  regfree(&re);

  /* REG_PEND with re_endp before the pattern. */
  {
    const char *pat = "abc";
    re.re_endp = pat;
    CHECK(regcomp(&re, pat + 1, REG_PEND) == REG_INVARG);
  }
  /* NULL preg (upstream crashes). */
  CHECK(regcomp(NULL, "a", 0) == REG_INVARG);
  CHECK(regexec(NULL, "a", 0, NULL, 0) == REG_INVARG);
  regfree(NULL);
}

int main(void) {
  compile_flags();
  match_flags();
  groups();
  errors();
  negative();
  return report();
}
