/* seeds IN OUT [WIDTH]: converts the engine fuzzer's seeds
(fuzz/src/bin/seed.rs, the header of fuzz/src/lib.rs) in directory IN into
pcre2_fuzzsupport.c inputs in directory OUT, one file per seed
(fuzz/abi/README.md), for the harness built at WIDTH (8, the default, 16
or 32 bits, #2221).

A seed is an 18-byte header (compile options at bytes 0..4, match options
at 8..12, the pattern length at 16..18, little-endian), the pattern, then
the subject. The harness's input is 8 bytes of options, read as a
native-endian uint64_t whose high half is the compile options and low half
the match options (both architectures cg-pcre2 supports are little-endian),
then code units it uses as both the pattern and the subject. So an output
is those 8 bytes and the pattern; the seed's subject is dropped. At 16 and
32 bits the pattern's units are written little-endian (both architectures
again): a pattern that is valid UTF-8 as its code points in UTF-16 or
UTF-32, any other one a unit per byte. Each output
is named after a hash of its bytes, so seeds with the same output give one
file. */

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define HEADER_LEN 18
#define MAX_SEED (1u << 20)

static uint32_t le32(const unsigned char *p)
{
return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 |
  (uint32_t)p[3] << 24;
}

/* FNV-1a: an output file is named after its bytes. */
static uint64_t fnv(const unsigned char *p, size_t n)
{
uint64_t h = 0xcbf29ce484222325ULL;
for (size_t i = 0; i < n; i++) { h ^= p[i]; h *= 0x100000001b3ULL; }
return h;
}

/* The code point of the UTF-8 sequence at p[0..n), and its length in *len;
-1 when it is not a valid one (overlong, a surrogate, above U+10FFFF,
truncated). */
static long utf8(const unsigned char *p, size_t n, size_t *len)
{
unsigned long c;
size_t k;
if (p[0] < 0x80) { *len = 1; return p[0]; }
if (p[0] >= 0xc2 && p[0] < 0xe0) { k = 2; c = p[0] & 0x1f; }
else if (p[0] >= 0xe0 && p[0] < 0xf0) { k = 3; c = p[0] & 0x0f; }
else if (p[0] >= 0xf0 && p[0] < 0xf5) { k = 4; c = p[0] & 0x07; }
else return -1;
if (n < k) return -1;
for (size_t i = 1; i < k; i++)
  {
  if ((p[i] & 0xc0) != 0x80) return -1;
  c = c << 6 | (p[i] & 0x3f);
  }
if ((k == 3 && c < 0x800) || (k == 4 && c < 0x10000) || c > 0x10ffff ||
    (c >= 0xd800 && c < 0xe000))
  return -1;
*len = k;
return (long)c;
}

/* Appends unit u, little-endian at `bytes` bytes, to out at *at. */
static void put_unit(unsigned char *out, size_t *at, unsigned long u,
  int bytes)
{
for (int i = 0; i < bytes; i++) out[(*at)++] = (unsigned char)(u >> (8 * i));
}

/* The pattern p[0..n) at `bytes` bytes a unit into out; its length in
bytes. */
static size_t widen(const unsigned char *p, size_t n, int bytes,
  unsigned char *out)
{
size_t at = 0, i, len;
if (bytes == 1) { memcpy(out, p, n); return n; }
for (i = 0; i < n; i += len)
  if (utf8(p + i, n - i, &len) < 0) break;
if (i < n)
  {
  for (i = 0; i < n; i++) put_unit(out, &at, p[i], bytes);
  return at;
  }
for (i = 0; i < n; i += len)
  {
  unsigned long c = (unsigned long)utf8(p + i, n - i, &len);
  if (bytes == 2 && c >= 0x10000)
    {
    put_unit(out, &at, 0xd800 + ((c - 0x10000) >> 10), 2);
    put_unit(out, &at, 0xdc00 + ((c - 0x10000) & 0x3ff), 2);
    }
  else
    put_unit(out, &at, c, bytes);
  }
return at;
}

int main(int argc, char **argv)
{
DIR *d;
struct dirent *e;
static unsigned char in[MAX_SEED], out[4 * MAX_SEED + 8];
size_t converted = 0;
int bytes = 1;

if (argc == 4 && strcmp(argv[3], "8") == 0) bytes = 1;
else if (argc == 4 && strcmp(argv[3], "16") == 0) bytes = 2;
else if (argc == 4 && strcmp(argv[3], "32") == 0) bytes = 4;
else if (argc != 3)
  { fprintf(stderr, "usage: seeds IN OUT [8|16|32]\n"); return 2; }
d = opendir(argv[1]);
if (d == NULL)
  { fprintf(stderr, "seeds: %s: %s\n", argv[1], strerror(errno)); return 1; }
while ((e = readdir(d)) != NULL)
  {
  char path[4096];
  FILE *f;
  int fd;
  size_t n, plen;
  uint64_t options, h;

  if (e->d_name[0] == '.') continue;
  if ((size_t)snprintf(path, sizeof(path), "%s/%s", argv[1], e->d_name) >=
      sizeof(path)) continue;
  f = fopen(path, "rb");
  if (f == NULL) continue;
  n = fread(in, 1, sizeof(in), f);
  fclose(f);
  if (n < HEADER_LEN) continue;

  plen = (size_t)in[16] | (size_t)in[17] << 8;
  if (plen > n - HEADER_LEN) plen = n - HEADER_LEN;
  options = (uint64_t)le32(in) << 32 | le32(in + 8);
  memcpy(out, &options, 8);
  plen = widen(in + HEADER_LEN, plen, bytes, out + 8);

  h = fnv(out, plen + 8);
  if ((size_t)snprintf(path, sizeof(path), "%s/abi-%016llx", argv[2],
      (unsigned long long)h) >= sizeof(path)) continue;
  /* Mode 0644: open(2) rather than fopen, which creates with 0666. */
  fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
  f = fd < 0 ? NULL : fdopen(fd, "wb");
  if (f == NULL || fwrite(out, 1, plen + 8, f) != plen + 8 || fclose(f) != 0)
    { fprintf(stderr, "seeds: %s: %s\n", path, strerror(errno)); return 1; }
  converted++;
  }
closedir(d);
printf("seeds: %zu seeds converted into %s\n", converted, argv[2]);
return 0;
}
