/* tests/consumers/libselinux/count.c: an LD_PRELOAD shim that counts the
 * calls libselinux makes to pcre2_compile and pcre2_serialize_decode and
 * passes each on to the real library (RTLD_NEXT). At exit it writes
 * "compile N decode N" to file descriptor 9, which run.sh opens for
 * appending (when it is not open, nothing is written). run.sh uses it to
 * prove which path selabel_open took for a file_contexts.bin: decoding
 * the precompiled regexes, or recompiling them from their text. */
#define _GNU_SOURCE
#define PCRE2_CODE_UNIT_WIDTH 8
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <pcre2.h>

static unsigned long compiles, decodes;

pcre2_code *pcre2_compile_8(PCRE2_SPTR pattern, PCRE2_SIZE length,
			    uint32_t options, int *errorcode,
			    PCRE2_SIZE *erroroffset, pcre2_compile_context *ccontext)
{
	static pcre2_code *(*real)(PCRE2_SPTR, PCRE2_SIZE, uint32_t, int *,
				   PCRE2_SIZE *, pcre2_compile_context *);

	if (!real)
		*(void **)&real = dlsym(RTLD_NEXT, "pcre2_compile_8");
	if (!real)
		abort();
	compiles++;
	return real(pattern, length, options, errorcode, erroroffset, ccontext);
}

int32_t pcre2_serialize_decode_8(pcre2_code **codes, int32_t number_of_codes,
				 const uint8_t *bytes, pcre2_general_context *gcontext)
{
	static int32_t (*real)(pcre2_code **, int32_t, const uint8_t *,
			       pcre2_general_context *);

	if (!real)
		*(void **)&real = dlsym(RTLD_NEXT, "pcre2_serialize_decode_8");
	if (!real)
		abort();
	decodes++;
	return real(codes, number_of_codes, bytes, gcontext);
}

__attribute__((destructor)) static void report(void)
{
	dprintf(9, "compile %lu decode %lu\n", compiles, decodes);
}
