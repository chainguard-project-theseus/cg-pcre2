/*
 * tests/consumers/postgis/shim/postgres.h: the part of PostgreSQL's
 * server API that address_standardizer's parseaddress-api.c and hash.c
 * use, on the C library, so they build outside a server (README.md).
 * parseaddress-api.c only allocates (palloc0, pstrdup) and logs debug
 * notices (elog, compiled out).
 */
#ifndef CG_PCRE2_POSTGIS_SHIM_POSTGRES_H
#define CG_PCRE2_POSTGIS_SHIM_POSTGRES_H

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define palloc(n) malloc(n)
#define palloc0(n) calloc(1, (n))
#define pfree(p) free(p)
#define pstrdup(s) strdup(s)

#define NOTICE 18
#define ERROR 21
#define elog(level, ...) \
  do { fprintf(stderr, __VA_ARGS__); fputc('\n', stderr); \
       if ((level) >= ERROR) exit(2); } while (0)

#endif
