/* tests/consumers/qt/count.c: an LD_PRELOAD shim that counts the calls
 * QRegularExpression (libQt6Core) makes into libpcre2-16 and passes each
 * on to the real library (RTLD_NEXT): pcre2_jit_compile_16, how many
 * returned 0, and how many of those left PCRE2_INFO_JITSIZE above 0 (the
 * pattern reports itself JIT-compiled), and pcre2_match_16. At exit a
 * process that made any call writes one line to file descriptor 8, which
 * run.sh opens for appending:
 *
 *   jit_compile N ok N jitsize N match N config_jit N version TEXT
 *
 * where config_jit is pcre2_config_16(PCRE2_CONFIG_JIT) and TEXT is
 * pcre2_config_16(PCRE2_CONFIG_VERSION) of the library the process
 * loaded. run.sh sums the lines to show that Qt's JIT path ran, on cg-pcre2
 * as on libpcre2. When the descriptor is not open, nothing is written. */
#define _GNU_SOURCE
#define PCRE2_CODE_UNIT_WIDTH 16
#include <dlfcn.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <pcre2.h>

/* Qt's threadSafety test matches from several threads at once, so the
 * counters are atomic and the real functions are looked up once, under
 * pthread_once: the shim adds no data race of its own. */
static unsigned long compiles, oks, sized, matches;
static pthread_once_t once = PTHREAD_ONCE_INIT;
static int (*real_jit_compile)(pcre2_code_16 *, uint32_t);
static int (*real_info)(const pcre2_code_16 *, uint32_t, void *);
static int (*real_match)(const pcre2_code_16 *, PCRE2_SPTR16, PCRE2_SIZE,
			 PCRE2_SIZE, uint32_t, pcre2_match_data_16 *,
			 pcre2_match_context_16 *);
static int (*real_config)(uint32_t, void *);

static void *next(const char *name)
{
	void *f = dlsym(RTLD_NEXT, name);

	if (!f)
		abort();
	return f;
}

static void resolve(void)
{
	*(void **)&real_jit_compile = next("pcre2_jit_compile_16");
	*(void **)&real_info = next("pcre2_pattern_info_16");
	*(void **)&real_match = next("pcre2_match_16");
	*(void **)&real_config = next("pcre2_config_16");
}

static void count(unsigned long *n)
{
	__atomic_fetch_add(n, 1, __ATOMIC_RELAXED);
}

int pcre2_jit_compile_16(pcre2_code_16 *code, uint32_t options)
{
	size_t size = 0;
	int rc;

	pthread_once(&once, resolve);
	count(&compiles);
	rc = real_jit_compile(code, options);
	if (rc == 0) {
		count(&oks);
		if (real_info(code, PCRE2_INFO_JITSIZE, &size) == 0 && size > 0)
			count(&sized);
	}
	return rc;
}

int pcre2_match_16(const pcre2_code_16 *code, PCRE2_SPTR16 subject,
		   PCRE2_SIZE length, PCRE2_SIZE start, uint32_t options,
		   pcre2_match_data_16 *data, pcre2_match_context_16 *context)
{
	pthread_once(&once, resolve);
	count(&matches);
	return real_match(code, subject, length, start, options, data, context);
}

__attribute__((destructor)) static void report(void)
{
	unsigned long c = __atomic_load_n(&compiles, __ATOMIC_RELAXED);
	unsigned long m = __atomic_load_n(&matches, __ATOMIC_RELAXED);
	PCRE2_UCHAR16 v[128];
	char text[128];
	uint32_t jit = 0;
	int n, i;

	if (!c && !m)
		return;
	pthread_once(&once, resolve);
	if (real_config(PCRE2_CONFIG_JIT, &jit) < 0)
		jit = 0;
	/* The 16-bit library returns the version in 16-bit code units. */
	n = real_config(PCRE2_CONFIG_VERSION, NULL);
	if (n <= 0 || n > (int)(sizeof v / sizeof v[0]) ||
	    real_config(PCRE2_CONFIG_VERSION, v) != n)
		n = 1, v[0] = 0;
	for (i = 0; i < n; i++)
		text[i] = v[i] < 0x80 ? (char)v[i] : '?';
	text[n - 1] = 0;
	dprintf(8, "jit_compile %lu ok %lu jitsize %lu match %lu config_jit %u version %s\n",
		c, __atomic_load_n(&oks, __ATOMIC_RELAXED),
		__atomic_load_n(&sized, __ATOMIC_RELAXED), m, (unsigned)jit,
		text);
}
