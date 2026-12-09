/* tests/consumers/rizin/count.c: an LD_PRELOAD shim that counts the calls
 * librz_util makes to pcre2_compile_8, _16, _32 and pcre2_match_8, _16,
 * _32, and passes each on to the real library (RTLD_NEXT). At exit a
 * process that made any call appends one line to the file named by
 * RZ_PCRE2_COUNTS:
 *
 *   compile8 N match8 N compile16 N match16 N compile32 N match32 N
 *
 * run.sh sums the lines of every process (rz-test starts a rizin per
 * test, which inherits the environment) and fails unless the 16- and
 * 32-bit functions were called on cg-pcre2. A path is used rather than an
 * inherited descriptor because rz-test's children need not keep one. The
 * line goes out in one O_APPEND write, so parallel processes do not
 * interleave. No pcre2.h: the arguments are passed on as they are. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <fcntl.h>
#include <pthread.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>

typedef void *(*compile_fn)(const void *, size_t, uint32_t, int *, size_t *,
			    void *);
typedef int (*match_fn)(const void *, const void *, size_t, size_t, uint32_t,
			void *, void *);

static unsigned long compiles[3], matches[3];
static compile_fn real_compile[3];
static match_fn real_match[3];
static pthread_once_t once = PTHREAD_ONCE_INIT;

static void *next(const char *name)
{
	void *f = dlsym(RTLD_NEXT, name);

	if (!f)
		abort();
	return f;
}

static void resolve(void)
{
	*(void **)&real_compile[0] = next("pcre2_compile_8");
	*(void **)&real_compile[1] = next("pcre2_compile_16");
	*(void **)&real_compile[2] = next("pcre2_compile_32");
	*(void **)&real_match[0] = next("pcre2_match_8");
	*(void **)&real_match[1] = next("pcre2_match_16");
	*(void **)&real_match[2] = next("pcre2_match_32");
}

#define WIDTH(w, i)                                                           \
	void *pcre2_compile_##w(const void *p, size_t n, uint32_t o, int *e,  \
				size_t *off, void *cc)                        \
	{                                                                     \
		pthread_once(&once, resolve);                                 \
		__atomic_fetch_add(&compiles[i], 1, __ATOMIC_RELAXED);        \
		return real_compile[i](p, n, o, e, off, cc);                  \
	}                                                                     \
	int pcre2_match_##w(const void *c, const void *s, size_t n, size_t st, \
			    uint32_t o, void *md, void *mc)                   \
	{                                                                     \
		pthread_once(&once, resolve);                                 \
		__atomic_fetch_add(&matches[i], 1, __ATOMIC_RELAXED);         \
		return real_match[i](c, s, n, st, o, md, mc);                 \
	}

WIDTH(8, 0)
WIDTH(16, 1)
WIDTH(32, 2)

__attribute__((destructor)) static void report(void)
{
	unsigned long c[3], m[3], any = 0;
	const char *path = getenv("RZ_PCRE2_COUNTS");
	char line[256];
	int i, n, fd;

	for (i = 0; i < 3; i++) {
		c[i] = __atomic_load_n(&compiles[i], __ATOMIC_RELAXED);
		m[i] = __atomic_load_n(&matches[i], __ATOMIC_RELAXED);
		any |= c[i] | m[i];
	}
	if (!any || !path)
		return;
	n = snprintf(line, sizeof line,
		     "compile8 %lu match8 %lu compile16 %lu match16 %lu compile32 %lu match32 %lu\n",
		     c[0], m[0], c[1], m[1], c[2], m[2]);
	if (n <= 0 || n >= (int)sizeof line)
		return;
	fd = open(path, O_WRONLY | O_APPEND | O_CREAT | O_CLOEXEC, 0644);
	if (fd < 0)
		return;
	/* A short write loses one process's line: run.sh sees fewer calls. */
	if (write(fd, line, (size_t)n) != n) {
	}
	close(fd);
}
