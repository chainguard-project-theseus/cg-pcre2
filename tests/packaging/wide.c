/* tests/packaging/wide.c: built once against Wolfi's pcre2-dev by swap.sh,
   then run on Wolfi's libraries, on cg-pcre2's and on Wolfi's again: 16-
   and 32-bit matches and the POSIX wrapper. */
#define PCRE2_CODE_UNIT_WIDTH 0
#include <pcre2.h>
#include <pcre2posix.h>
#include <stdio.h>

#define MATCH(W, PAT, SUB)                                                   \
  do {                                                                       \
    int err;                                                                 \
    PCRE2_SIZE off;                                                          \
    pcre2_code_##W *re =                                                     \
        pcre2_compile_##W(PAT, PCRE2_ZERO_TERMINATED, PCRE2_UTF, &err, &off, \
                          NULL);                                             \
    if (re == NULL) {                                                        \
      printf(#W " compile error %d at %d\n", err, (int)off);                 \
      break;                                                                 \
    }                                                                        \
    pcre2_match_data_##W *md =                                               \
        pcre2_match_data_create_from_pattern_##W(re, NULL);                  \
    int rc = pcre2_match_##W(re, SUB, PCRE2_ZERO_TERMINATED, 0, 0, md, NULL); \
    PCRE2_SIZE *ov = pcre2_get_ovector_pointer_##W(md);                      \
    printf(#W " rc %d", rc);                                                 \
    for (int i = 0; i < rc; i++)                                             \
      printf(" %d-%d", (int)ov[2 * i], (int)ov[2 * i + 1]);                  \
    printf("\n");                                                            \
    pcre2_match_data_free_##W(md);                                           \
    pcre2_code_free_##W(re);                                                 \
  } while (0)

int main(void) {
  static const PCRE2_UCHAR16 p16[] = {'(', '\\', 'w', '+', ')', 0x00e9, 0};
  static const PCRE2_UCHAR16 s16[] = {'c', 'a', 'f', 0x00e9, '!', 0};
  static const PCRE2_UCHAR32 p32[] = {'(', '?', 'i', ')', 0x1f600, '+',
                                      '(', '.', ')', 0};
  static const PCRE2_UCHAR32 s32[] = {'x', 0x1f600, 0x1f600, 'y', 0};
  MATCH(16, p16, s16);
  MATCH(32, p32, s32);

  regex_t re;
  regmatch_t m[3];
  if (regcomp(&re, "b(c+)(d?)", REG_EXTENDED) == 0) {
    int rc = regexec(&re, "abccde", 3, m, 0);
    /* m is only written on a match. */
    if (rc == 0)
      printf("posix rc %d %d-%d %d-%d nsub %d\n", rc, (int)m[0].rm_so,
             (int)m[0].rm_eo, (int)m[1].rm_so, (int)m[1].rm_eo,
             (int)re.re_nsub);
    else
      printf("posix rc %d\n", rc);
    printf("posix nomatch %d\n", regexec(&re, "xyz", 0, NULL, 0));
    regfree(&re);
  }
  char buf[64];
  regerror(REG_NOMATCH, NULL, buf, sizeof buf);
  printf("posix regerror \"%s\"\n", buf);
  return 0;
}
