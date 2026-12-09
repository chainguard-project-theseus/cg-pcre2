/* tests/abi/wide/mixed.c: libpcre2-8, -16 and -32 in one process
(ci/abi.sh, design 4.9 rule 7, 5.1).

A multi-width program: PCRE2_CODE_UNIT_WIDTH 0, the width-suffixed names
only, linked with -lpcre2-8 -lpcre2-16 -lpcre2-32. It compiles and matches
one pattern at each width, keeps all three alive at once, and checks that
each library sees its own objects only: an object of one width passed to
another width's function is PCRE2_ERROR_BADMAGIC (or NULL), or
PCRE2_ERROR_BADMODE for a code object where libpcre2 checks the width,
never misread.
Every check prints a line; the exit status is the number of failures. */

#define PCRE2_CODE_UNIT_WIDTH 0
#include <pcre2.h>

#include <stdint.h>
#include <stdio.h>
#include <string.h>

#include "../check.h"

/* The pattern "(?<n>b+)c" and the subject "abbcd" at each width. */
static const PCRE2_UCHAR8 pat8[] = "(?<n>b+)c";
static const PCRE2_UCHAR16 pat16[] = {'(', '?', '<', 'n', '>', 'b',
                                      '+', ')', 'c', 0};
static const PCRE2_UCHAR32 pat32[] = {'(', '?', '<', 'n', '>', 'b',
                                      '+', ')', 'c', 0};
static const PCRE2_UCHAR8 sub8[] = "abbcd";
static const PCRE2_UCHAR16 sub16[] = {'a', 'b', 'b', 'c', 'd', 0};
static const PCRE2_UCHAR32 sub32[] = {'a', 'b', 'b', 'c', 'd', 0};

int main(void) {
  int err = 0;
  PCRE2_SIZE off = 0;
  uint32_t n = 0;

  /* Every library reports the full set, and its own link size. */
  CHECK(pcre2_config_8(PCRE2_CONFIG_COMPILED_WIDTHS, &n) == 0 && n == 7);
  CHECK(pcre2_config_16(PCRE2_CONFIG_COMPILED_WIDTHS, &n) == 0 && n == 7);
  CHECK(pcre2_config_32(PCRE2_CONFIG_COMPILED_WIDTHS, &n) == 0 && n == 7);
  CHECK(pcre2_config_8(PCRE2_CONFIG_EFFECTIVE_LINKSIZE, &n) == 0 && n == 2);
  CHECK(pcre2_config_16(PCRE2_CONFIG_EFFECTIVE_LINKSIZE, &n) == 0 && n == 2);
  CHECK(pcre2_config_32(PCRE2_CONFIG_EFFECTIVE_LINKSIZE, &n) == 0 && n == 4);
  printf("     cg_pcre2_version: %s\n", cg_pcre2_version());

  pcre2_code_8 *re8 =
      pcre2_compile_8(pat8, PCRE2_ZERO_TERMINATED, 0, &err, &off, NULL);
  pcre2_code_16 *re16 =
      pcre2_compile_16(pat16, PCRE2_ZERO_TERMINATED, 0, &err, &off, NULL);
  pcre2_code_32 *re32 =
      pcre2_compile_32(pat32, PCRE2_ZERO_TERMINATED, 0, &err, &off, NULL);
  CHECK(re8 != NULL && re16 != NULL && re32 != NULL);
  pcre2_match_data_8 *md8 = pcre2_match_data_create_from_pattern_8(re8, NULL);
  pcre2_match_data_16 *md16 =
      pcre2_match_data_create_from_pattern_16(re16, NULL);
  pcre2_match_data_32 *md32 =
      pcre2_match_data_create_from_pattern_32(re32, NULL);
  CHECK(md8 != NULL && md16 != NULL && md32 != NULL);

  /* The same match at each width, interleaved. */
  CHECK(pcre2_match_8(re8, sub8, 5, 0, 0, md8, NULL) == 2);
  CHECK(pcre2_match_16(re16, sub16, 5, 0, 0, md16, NULL) == 2);
  CHECK(pcre2_match_32(re32, sub32, 5, 0, 0, md32, NULL) == 2);
  PCRE2_SIZE *o8 = pcre2_get_ovector_pointer_8(md8);
  PCRE2_SIZE *o16 = pcre2_get_ovector_pointer_16(md16);
  PCRE2_SIZE *o32 = pcre2_get_ovector_pointer_32(md32);
  CHECK(o8[0] == 1 && o8[1] == 4 && o8[2] == 1 && o8[3] == 3);
  CHECK(memcmp(o8, o16, 4 * sizeof(PCRE2_SIZE)) == 0);
  CHECK(memcmp(o8, o32, 4 * sizeof(PCRE2_SIZE)) == 0);
  const PCRE2_UCHAR16 name16[] = {'n', 0};
  const PCRE2_UCHAR32 name32[] = {'n', 0};
  CHECK(pcre2_substring_number_from_name_8(re8, (PCRE2_SPTR8) "n") == 1);
  CHECK(pcre2_substring_number_from_name_16(re16, name16) == 1);
  CHECK(pcre2_substring_number_from_name_32(re32, name32) == 1);

  /* Negative: objects of another width are refused (design 4.9 rule 7).
     A pcre2_code_8 given to pcre2_match_16 is PCRE2_ERROR_BADMODE, as in
     libpcre2, and so are the other pairings and pcre2_pattern_info (#392);
     foreign match data is PCRE2_ERROR_BADMAGIC, and so is a block that is
     not a code object. */
  CHECK(pcre2_match_16((pcre2_code_16 *)re8, sub16, 5, 0, 0, md16, NULL) ==
        PCRE2_ERROR_BADMODE);
  CHECK(pcre2_match_32((pcre2_code_32 *)re16, sub32, 5, 0, 0, md32, NULL) ==
        PCRE2_ERROR_BADMODE);
  CHECK(pcre2_match_8((pcre2_code_8 *)re32, sub8, 5, 0, 0, md8, NULL) ==
        PCRE2_ERROR_BADMODE);
  CHECK(pcre2_match_16(re16, sub16, 5, 0, 0, (pcre2_match_data_16 *)md8,
                       NULL) == PCRE2_ERROR_BADMAGIC);
  CHECK(pcre2_pattern_info_32((pcre2_code_32 *)re8, PCRE2_INFO_CAPTURECOUNT,
                              &n) == PCRE2_ERROR_BADMODE);
  CHECK(pcre2_pattern_info_8((pcre2_code_8 *)re16, PCRE2_INFO_CAPTURECOUNT,
                             &n) == PCRE2_ERROR_BADMODE);
  pcre2_compile_context_16 *cc16 = pcre2_compile_context_create_16(NULL);
  CHECK(cc16 != NULL);
  CHECK(pcre2_match_16((pcre2_code_16 *)cc16, sub16, 5, 0, 0, md16, NULL) ==
        PCRE2_ERROR_BADMAGIC);
  CHECK(pcre2_pattern_info_8((pcre2_code_8 *)cc16, PCRE2_INFO_CAPTURECOUNT,
                             &n) == PCRE2_ERROR_BADMAGIC);
  pcre2_compile_context_free_16(cc16);
  CHECK(cg_pcre2_pattern_flags_16((pcre2_code_16 *)re32, &n) ==
        PCRE2_ERROR_BADMAGIC);
  CHECK(pcre2_code_copy_16((pcre2_code_16 *)re8) == NULL);
  CHECK(pcre2_match_data_create_from_pattern_32((pcre2_code_32 *)re16,
                                                NULL) == NULL);
  /* A free of a foreign object is ignored: the objects still work. */
  pcre2_code_free_16((pcre2_code_16 *)re8);
  pcre2_match_data_free_32((pcre2_match_data_32 *)md16);
  CHECK(pcre2_match_8(re8, sub8, 5, 0, 0, md8, NULL) == 2);
  CHECK(pcre2_match_16(re16, sub16, 5, 0, 0, md16, NULL) == 2);

  pcre2_match_data_free_8(md8);
  pcre2_match_data_free_16(md16);
  pcre2_match_data_free_32(md32);
  pcre2_code_free_8(re8);
  pcre2_code_free_16(re16);
  pcre2_code_free_32(re32);
  return report();
}
