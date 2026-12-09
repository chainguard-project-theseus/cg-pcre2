/* tests/abi/wide/upstream/bind.c: a program built against Wolfi's pcre2-dev
(ci/abi.sh, design 5.2).

ci/abi.sh compiles it against /usr/include/pcre2.h (never include/) with
-DPCRE2_CODE_UNIT_WIDTH=16 or 32 and links it against Wolfi's own
libpcre2-16.so.0 or libpcre2-32.so.0, so its imports carry the
PCRE2_10.47 version node that real libpcre2 binaries need. Run with
LD_BIND_NOW=1 and cg-pcre2's libraries first on the library path, it must
load, bind every import, and match. It prints pcre2_config's version text
(which names cg-pcre2 when cg-pcre2's library was loaded) and exits 0 on
success. */

#include <pcre2.h>

#include <stdio.h>

int main(void) {
  PCRE2_UCHAR buf[128];
  char ascii[128];
  int len = pcre2_config(PCRE2_CONFIG_VERSION, NULL);
  if (len <= 0 || len > (int)(sizeof buf / sizeof buf[0])) return 2;
  if (pcre2_config(PCRE2_CONFIG_VERSION, buf) != len) return 3;
  for (int i = 0; i < len; i++) ascii[i] = (char)buf[i];
  ascii[len - 1] = 0;
  printf("%s\n", ascii);

  static const PCRE2_UCHAR pattern[] = {'a', '(', 'b', '+', ')', 'c', 0};
  static const PCRE2_UCHAR subject[] = {'x', 'a', 'b', 'b', 'c', 0x100, 0};
  int err = 0;
  PCRE2_SIZE off = 0;
  pcre2_code *re =
      pcre2_compile(pattern, PCRE2_ZERO_TERMINATED, 0, &err, &off, NULL);
  if (re == NULL) return 4;
  pcre2_match_data *md = pcre2_match_data_create_from_pattern(re, NULL);
  if (md == NULL) return 5;
  int rc = pcre2_match(re, subject, 6, 0, 0, md, NULL);
  PCRE2_SIZE *ov = pcre2_get_ovector_pointer(md);
  int ok = rc == 2 && ov[0] == 1 && ov[1] == 5 && ov[2] == 2 && ov[3] == 4;
  pcre2_match_data_free(md);
  pcre2_code_free(re);
  return ok ? 0 : 6;
}
