/* tests/consumers/systemd/probe.c: what systemd's dlopen_pcre2() does
 * (src/shared/pcre2-util.c): dlopen("libpcre2-8.so.0") and dlsym, without
 * a version, the seven _8 names it uses. Prints one "name object" line per
 * name (the object dladdr says defines it, or "MISSING") and exits 1 if
 * the library or a name did not resolve. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>

static const char *const names[] = {
	"pcre2_match_data_create_8", "pcre2_match_data_free_8",
	"pcre2_code_free_8",         "pcre2_compile_8",
	"pcre2_get_error_message_8", "pcre2_match_8",
	"pcre2_get_ovector_pointer_8",
};

int main(void)
{
	/* systemd's dlopen_many_sym_or_warn() flags. */
	void *dl = dlopen("libpcre2-8.so.0", RTLD_NOW | RTLD_NODELETE);
	int rc = 0;

	if (!dl) {
		printf("dlopen MISSING: %s\n", dlerror());
		return 1;
	}
	for (size_t i = 0; i < sizeof names / sizeof names[0]; i++) {
		void *p = dlsym(dl, names[i]);
		Dl_info info;

		if (!p || !dladdr(p, &info) || !info.dli_fname) {
			printf("%s MISSING\n", names[i]);
			rc = 1;
			continue;
		}
		printf("%s %s\n", names[i], info.dli_fname);
	}
	return rc;
}
