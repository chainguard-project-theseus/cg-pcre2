# exim

exim's regex paths on cg-pcre2's `libpcre2-8.so.0`, as a **differential**:
exim's own test suite needs root, fixed users and hosts, and a source
checkout the release does not contain, so `run.sh` puts a fixed script of
inputs through an exim built from the release Wolfi ships, once on the
system libpcre2-8 and once on cg-pcre2's, and reports each case whose
output differs.

- **Version.** exim 4.100.1, the release Wolfi's `exim-4.100.1` is built
  from (`exim.yaml` at `wolfi-dev/os` main, 2026-10-23). `run.sh` fetches
  `exim-4.100.1.tar.gz` from downloads.exim.org's `exim4/old/`, which
  keeps every release, pinned by SHA-256; its tar is byte-identical to
  the `.tar.xz` Wolfi pins, and the `.gz` needs no `xz`.
- **Build.** `make` with `Local/Makefile` from `Local.Makefile.in`: the
  regex-relevant part of Wolfi's `exim/exim.Makefile` (PCRE2 through
  `pcre2-config`, that is Wolfi's `pcre2-dev`; tdb hints databases;
  content scanning, for the `regex` and `mime_regex` ACL conditions; the
  redirect router, with Exim and Sieve filters; lsearch lookups). TLS,
  the SQL and LDAP lookups, SPF, IDN and the authenticators are off:
  nothing here uses them. Paths point into the scratch directory, and
  the exim user is uid 65534.
- **Proof.** `loaded` on `exim -be` of a `${if match}`.
- **What runs.** 149 cases, each one exim invocation per library with
  `-C exim.conf.in` (the run-time configuration). Their outputs (message
  ids, time stamps and pids normalized away), and exit statuses, are
  compared:
  - `expand:ID`: the 85 expansions of `expand.txt` through `exim -be`:
    `${if match}` with `$0`..`$9`, `${sg}` (empty matches, `\K`,
    lookbehind, UTF), `${extract}`, `${map}`, `${filter}`, `forany` and
    `forall` over regex results, `match_domain`, `match_address` and
    `match_local_part` against named lists with `^` patterns,
    `nwildlsearch` regex keys (`wild.lsearch`), and compile errors, whose
    text and offset exim prints.
  - `smtp`: `session.smtp` through `exim -bh` (host checking): regexes in
    the RCPT ACL's `local_parts` and `domains` lists, and the `regex` and
    `mime_regex` ACL conditions with `$regex1`.. on `message.eml`, a
    multipart message with quoted-printable and base64 parts.
  - `sieve:ID` and `sieve-big:ID`: the 26 tests of `sieve.txt` through
    `exim -bf` on `message.eml` and on a generated message with parts of
    about 15 KiB. exim 4.100's Sieve `body` test (RFC 5173) is exim's
    `pcre2_dfa_match` user: it turns each key into a regex and scans the
    decoded body in 4 KiB pieces with `PCRE2_PARTIAL_SOFT`,
    `PCRE2_DFA_SHORTEST` and `PCRE2_NOTBOL`, and `:content` finds the MIME
    boundaries the same way with `PCRE2_DFA_RESTART`. The large parts make
    keys and boundaries span pieces. Sieve prints its decisions only in
    its debug output, so the compared output is the `if true|false`,
    `redirect`, error and regex lines of `-d-all+filter`.
  - `filter:ID`: the Exim filter `matches` conditions of `filter.txt`
    through `exim -bf`, with their `$1`.. captures.
- **Checks.** A few known answers of the system run (`check` in `run.sh`)
  guard against a script that stopped reaching exim's regex code, which
  would otherwise pass by failing the same way on both libraries; and the
  run fails if fewer than 100 cases ran.
- **Left out.** exim's test suite (`test/` is not in the release, and it
  needs root and a fixed host setup, as the issue says). Delivery, the
  daemon and DKIM/DMARC (`dmarc_native.c` and the smtp transport match
  regexes the configuration sets; the same `pcre2_match` path).
- **Time.** `run.sh` takes about 4 seconds on the arm64 GCE builder (32
  vCPUs, source cached) and 7 with 8 CPUs, the check's `large`; `make
  remote TARGET=consumers NAME=exim` takes 16 seconds in all on both the
  arm64 and the amd64 builder. The check's `exim` instance (arm64,
  `large`) takes 35 seconds, building cg-pcre2 included. Far inside its 50
  minutes.

## Expected failures

None: every case gives the same output on both libraries.

## Packages

`tdb-dev` (exim's hints databases, as Wolfi builds it) and `perl` (the
build checks its Perl utilities).
