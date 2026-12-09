# cg-pcre2 build entry points. Each target runs its command on this
# machine (Linux only), which needs the packages CONTRIBUTING.md names.
# `verus` checks the Verus proofs and `kani` the Kani harnesses. `make
# help` lists the targets.

# develop.mk, when it is there, sets RUN (how a target runs its command)
# and NATIVE, and adds targets. Without it every command runs here.
-include develop.mk
.DEFAULT_GOAL := help
NATIVE ?= 1
RUN    ?= sh -c

.PHONY: help run build test lint smoke conformance consumers fuzz bench bench-vm install melange verus kani miri

help: ## list the targets
	@awk -F':.*## ' '/^[a-z-]+:.*## / { printf "  %-14s %s\n", $$1, $$2 }' $(MAKEFILE_LIST)

run: ## one shell command: CMD='...' (escape $ as $$)
	$(RUN) '$(CMD)'

build: ## cargo build --release, then link libpcre2-8/16/32.so.0 and libpcre2-posix.so.3 (scripts/link-so.sh)
	$(RUN) 'cargo build --locked --release && sh scripts/link-so.sh release'

test: ## cargo test over the workspace and scripts/ucdgen, then the C ABI smoke test
	$(RUN) 'cargo test --locked --workspace \
	  && CARGO_TARGET_DIR=target/ucdgen cargo test --locked --manifest-path scripts/ucdgen/Cargo.toml \
	  && sh ci/abi.sh release'

lint: ## rustfmt --check, clippy -D warnings (the workspace, fuzz/ and scripts/ucdgen), the unsafe-root check, the header check and the on-request checks' fixture tests
	$(RUN) 'cargo fmt --all --check \
	  && cargo fmt --manifest-path scripts/ucdgen/Cargo.toml --check \
	  && cargo clippy --locked --workspace --all-targets -- -D warnings \
	  && CARGO_TARGET_DIR=target/fuzz cargo clippy --locked \
	       --manifest-path fuzz/Cargo.toml --all-targets -- -D warnings \
	  && CARGO_TARGET_DIR=target/ucdgen cargo clippy --locked \
	       --manifest-path scripts/ucdgen/Cargo.toml --all-targets -- -D warnings \
	  && sh ci/lint-unsafe.sh && sh ci/header-check.sh \
	  && sh ci/on-request-test.sh'

# The proof targets are the proved-port kit's (proved-port.mk, installed
# by the theseus-proved-port package under PROVED_PORT_HOME; its header
# lists them and their variables). They run where they are invoked:
# `verus` needs the Verus release and rustup toolchain verus/README.md
# names, and `kani` Kani 0.68.0. The verus and kani checks run these
# targets. `make verus` needs
# VERUS_BASE: the revision verus/FLOOR, verus/RLIMIT and the counter's
# other ratchets compare with, or `none` for a local run.
# `cargo verus focus` verifies the four crates and not their dependencies:
# vstd, the Verus release's own library, is verified with that release.
# The kani checks run two halves at once, KANI_ONLY=cg-pcre2-unicode and
# KANI_EXCLUDE=cg-pcre2-unicode; KANI_JOBS (4) harnesses run at once.
VERUS_CRATES = cg-pcre2-unicode cg-pcre2-syntax cg-pcre2 cg-pcre2-capi
KANI_CRATES  = $(VERUS_CRATES)
KANI_VERSION = 0.68.0
KANI_JOBS   ?= 4
# The proved-port kit, from the theseus-proved-port package. Set the
# port's variables (VERUS_CRATES, KANI_CRATES, KANI_NONE, ...) above this.
# PROVED_PORT_VERSION is the kit release, which the CI checks'
# theseus-proved-port pins name too; the kit targets fail on any other
# install. Where the package is not
# installed, the kit targets fail with the message below, and every other
# target still runs; point PROVED_PORT_HOME at a root laid out as
# /usr/share/proved-port (make/, templates/ and KIT) and VERUS_COUNT at a
# counter built from the kit at that tag to run them.
PROVED_PORT_VERSION = 0.4.8
PROVED_PORT_HOME ?= /usr/share/proved-port
ifneq ($(wildcard $(PROVED_PORT_HOME)/make/proved-port.mk),)
include $(PROVED_PORT_HOME)/make/proved-port.mk
else
PROVED_PORT_TARGETS = verus verus-proofs verus-count verus-count-test verus-headers kani kani-list kani-regular verify
.PHONY: $(PROVED_PORT_TARGETS)
$(PROVED_PORT_TARGETS):
	@echo "$@: no proved-port kit at $(PROVED_PORT_HOME): install theseus-proved-port~$(PROVED_PORT_VERSION), or set PROVED_PORT_HOME to a kit install root (make/, templates/ and KIT, as the package lays out /usr/share/proved-port)" >&2; exit 1
endif

miri: ## cg-pcre2-capi's tests under Miri with a pinned nightly (ci/miri.sh): Stacked Borrows, the thread tests over several seeds, Tree Borrows
	$(RUN) 'sh ci/miri.sh'

smoke: ## the C ABI smoke test only (ci/abi.sh: SONAME, version nodes, exports, tests/abi/smoke.c)
	$(RUN) 'cargo build --locked --release && sh ci/abi.sh release'

conformance: ## upstream testdata through pcre2test at 8, 16 and 32 bits against the deviations list (ARGS=--update drops fixed blocks from the list)
	PULL="tests/upstream/deviations.txt" $(RUN) 'sh ci/conformance.sh testdata $(ARGS)'

consumers: ## consumer test suites against cg-pcre2 (ci/consumers.sh): NAME=<name>, or every one
	$(RUN) 'sh ci/consumers.sh $(NAME)'

FUZZ_SECONDS ?= 600
FUZZ_JOBS     ?= 1
CG_PCRE2_CROSS_WIDTH ?= 0
fuzz: ## libFuzzer on the engine (ci/fuzz.sh) for FUZZ_SECONDS (600) with FUZZ_JOBS workers (1), CG_PCRE2_CROSS_WIDTH=1 for regex_wide's cross-width property
	PULL=target/fuzz/artifacts $(RUN) 'FUZZ_SECONDS=$(FUZZ_SECONDS) FUZZ_JOBS=$(FUZZ_JOBS) CG_PCRE2_CROSS_WIDTH=$(CG_PCRE2_CROSS_WIDTH) sh ci/fuzz.sh'

bench: ## benchmarks against libpcre2 and its JIT (ci/bench.sh, bench/README.md): NAME=<suite>, ARGS (results in target/remote-out)
	PULL=target/remote-out $(RUN) 'sh ci/bench.sh $(NAME) $(ARGS)'

# bench-vm: the reportable run, on a c4a and a c4 spot VM in PROJECT
# (ci/bench-vm.sh); results in target/vm-out/<run>/. Runs on this machine.
bench-vm: ## reportable benchmarks on GCE c4a and c4 spot VMs (ci/bench-vm.sh): PROJECT (required), NAME=<suite> (consumers), ARGS
	sh ci/bench-vm.sh --project "$(PROJECT)" --suite "$(or $(NAME),consumers)" -- $(ARGS)

# install: build, link, then scripts/install.sh writes the libpcre2-8 file set
# under DESTDIR at Wolfi's paths for PREFIX (design 5.4). With NATIVE=1
# (the default) it runs here, and DESTDIR defaults to empty; with NATIVE
# empty it runs through RUN, and DESTDIR defaults to dist.
DESTDIR ?= $(if $(strip $(NATIVE)),,dist)
INSTALL_ENV = DESTDIR="$(DESTDIR)" \
	$(foreach v,PREFIX LIBDIR INCLUDEDIR BINDIR,$(if $($(v)),$(v)="$($(v))"))
INSTALL_CMD = env $(INSTALL_ENV) sh -c 'cargo build --locked --release -p cg-pcre2-capi \
	  && sh scripts/link-so.sh release && sh scripts/install.sh'
install: ## build, link and install under DESTDIR + PREFIX (/usr/local)
	$(if $(strip $(NATIVE)),$(INSTALL_CMD),PULL=$(DESTDIR) $(RUN) '$(subst ','\'',$(INSTALL_CMD))')

# melange needs melange, bubblewrap and user namespaces. With NATIVE=1
# (the default) they must be installed already, and ci/melange.sh fails
# naming the one missing; with NATIVE empty, the command RUN runs installs
# the two first, and uses /var/tmp (TMPDIR) for the script and melange's
# workspace. The install is here, not in the script, so the melange check,
# whose environment names both, still fails closed when they are absent.
melange: ## melange build and test of contrib/wolfi/cg-pcre2.yaml, then provides and depends (ci/melange.sh; needs melange and bubblewrap)
	$(if $(strip $(NATIVE)),sh ci/melange.sh,$(RUN) 'apk add --no-cache melange bubblewrap && TMPDIR=/var/tmp sh ci/melange.sh')
