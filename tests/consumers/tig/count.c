/* tests/consumers/tig/count.c: an LD_PRELOAD shim that counts the calls
 * tig makes to the POSIX wrapper (pcre2posix.h maps regcomp, regexec,
 * regerror and regfree to pcre2_regcomp, ...) and passes each on to the
 * real library (RTLD_NEXT). At exit a process that made any call writes
 * "regcomp N regexec N regerror N regfree N" to file descriptor 8, which
 * run.sh opens for appending; run.sh sums the lines to show that tig's
 * test suite reached the library's four functions. Each regerror call
 * also writes "regerror CODE: MESSAGE" to file descriptor 9: tig shows the
 * message only on its status line, which its screen dumps leave out, so
 * this is how regex-test compares the messages. When a descriptor is not
 * open, nothing is written. */
#define _GNU_SOURCE
#define PCRE2_CODE_UNIT_WIDTH 8
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <pcre2posix.h>

static unsigned long comps, execs, errs, frees;

static void *next(const char *name)
{
	void *f = dlsym(RTLD_NEXT, name);

	if (!f)
		abort();
	return f;
}

int pcre2_regcomp(regex_t *preg, const char *pattern, int cflags)
{
	static int (*real)(regex_t *, const char *, int);

	if (!real)
		*(void **)&real = next("pcre2_regcomp");
	comps++;
	return real(preg, pattern, cflags);
}

int pcre2_regexec(const regex_t *preg, const char *string, size_t nmatch,
		  regmatch_t pmatch[], int eflags)
{
	static int (*real)(const regex_t *, const char *, size_t, regmatch_t *,
			   int);

	if (!real)
		*(void **)&real = next("pcre2_regexec");
	execs++;
	return real(preg, string, nmatch, pmatch, eflags);
}

size_t pcre2_regerror(int errcode, const regex_t *preg, char *errbuf,
		      size_t errbuf_size)
{
	static size_t (*real)(int, const regex_t *, char *, size_t);
	size_t n;

	if (!real)
		*(void **)&real = next("pcre2_regerror");
	errs++;
	n = real(errcode, preg, errbuf, errbuf_size);
	if (errbuf && errbuf_size > 0)
		dprintf(9, "regerror %d: %s\n", errcode, errbuf);
	return n;
}

void pcre2_regfree(regex_t *preg)
{
	static void (*real)(regex_t *);

	if (!real)
		*(void **)&real = next("pcre2_regfree");
	frees++;
	real(preg);
}

__attribute__((destructor)) static void report(void)
{
	if (comps || execs || errs || frees)
		dprintf(8, "regcomp %lu regexec %lu regerror %lu regfree %lu\n",
			comps, execs, errs, frees);
}
