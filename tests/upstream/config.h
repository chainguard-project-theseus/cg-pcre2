/* config.h for building pcre2test (tests/upstream/src) against cg-pcre2's
libraries on Linux. The 8-bit library is always on. CG_PCRE2_PCRE2TEST_WIDE
(ci/conformance.sh testdata and differential define it) also turns on 16-
and 32-bit support, so the same pcre2test runs -16 and -32 against
libpcre2-16.so.0 and libpcre2-32.so.0; the differential mode builds it
against Wolfi's libpcre2-8, -16 and -32 too, and ci/corpora.sh builds 8-bit
only, against Wolfi's libpcre2-8. The JIT is off in pcre2test itself:
pcre2test then never reads JIT internals, while the library still answers
pcre2_config(PCRE2_CONFIG_JIT) for itself. The limits and newline defaults
are upstream's (config.h.generic), which cg-pcre2 also uses (design 7). */

#define SUPPORT_PCRE2_8 1
#ifdef CG_PCRE2_PCRE2TEST_WIDE
#define SUPPORT_PCRE2_16 1
#define SUPPORT_PCRE2_32 1
#endif
#define SUPPORT_UNICODE 1

#define HAVE_ASSERT_H 1
#define HAVE_INTTYPES_H 1
#define HAVE_LIMITS_H 1
#define HAVE_SETRLIMIT 1
#define HAVE_STDINT_H 1
#define HAVE_STDIO_H 1
#define HAVE_STDLIB_H 1
#define HAVE_STRING_H 1
#define HAVE_STRINGS_H 1
#define HAVE_SYS_STAT_H 1
#define HAVE_SYS_TYPES_H 1
#define HAVE_UNISTD_H 1
#define HAVE_BUILTIN_MUL_OVERFLOW 1

#define HEAP_LIMIT 20000000
#define LINK_SIZE 2
#define MATCH_LIMIT 10000000
#define MATCH_LIMIT_DEPTH MATCH_LIMIT
#define MAX_NAME_COUNT 10000
#define MAX_NAME_SIZE 128
#define MAX_VARLOOKBEHIND 255
#define NEWLINE_DEFAULT 2
#define PARENS_NEST_LIMIT 250

#define PACKAGE "pcre2"
#define PACKAGE_NAME "PCRE2"
#define PACKAGE_VERSION "10.49"
#define VERSION "10.49"

#ifndef _GNU_SOURCE
#define _GNU_SOURCE 1
#endif
