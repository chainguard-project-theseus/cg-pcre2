# Named verbs and marks in native code (design note)

**Status: plan of record, partly built.** The mark route is built
(BT-mark part 3): `(*MARK:NAME)` and a named `(*COMMIT)`,
`(*PRUNE)` or `(*THEN)` run in native code outside UTF mode, with no
recursion, `(*ACCEPT)`, `(*SKIP:NAME)`, non-atomic lookaround,
variable-length lookbehind or scan_substring in the program. Since
BT-mark-rec a `(*MARK:NAME)` runs in native code beside
recursion too, outside UTF mode; a named cutting verb beside recursion
stays refused (`btrecurse::rec_cut`).
`(*SKIP:NAME)` landed in native code with BT-skipname (section 3.3)
beside a mark-setting verb, outside UTF mode, with no
lookaround, recursion or `(*ACCEPT)`: a search that finds its mark ends
the attempt natively; one that finds none bails to the VM, and a name
no `(*MARK)` of the program has keeps the VM (the not-found path)
unless every `(*SKIP:NAME)` names one mark, where native code
ignores it (BT-skipname-ign). A program with a `(*SKIP:NAME)`
and no mark-setting verb runs on the mark route too, with the ignore
template (BT-skipname-nomark). A non-empty site set's not-found
search still bails, but in one case: where an atomic group drops every
mark's frame (BT-skipname-hid), native code ignores the verb. Elsewhere
a per-pattern switch bounds what the bail costs
(`vm::bt::note_skip`: over windows of 64 native runs, the code
is turned off for the pattern when more than one in two bailed), not a
native not-found path. The remaining work is that path and the exclusions above. This note says what it would take
to bring the named verbs and marks into the state model (`vm/spec.rs`) and
the native backtracking code, how to cut the work, what each slice moves
in the census, and what stays refused.

## 1. Scope and the current refusal

The verbs concerned are `(*MARK:NAME)` (`(*:NAME)`), `(*PRUNE:NAME)`,
`(*THEN:NAME)`, `(*COMMIT:NAME)`, `(*SKIP:NAME)`, and the two forms the
compiler lowers to a mark: `(*ACCEPT:NAME)` is `Verb { Mark, name }` then
an unnamed `Verb { Accept }`, and `(*FAIL:NAME)` is a mark then
`Inst::Fail` (`compile::adv`, the `VerbKind::Accept` and `VerbKind::Fail`
arms). An unnamed `(*MARK)` is a compile error and an unnamed `(*FAIL)` is
`Inst::Fail`, which native code already takes, so neither needs work. The
compiler emits one unnamed `Verb { Mark }` of its own, the hider of a
possessive group repeat (item 4); native code does not take it, so a
program with one runs on the matcher.

Before the mark route, three places refused every named verb. As built
(BT-mark part 3):

- `spec::verb_kind` still returns `None` for `Inst::Verb { name: Some(_),
  .. }` and for `Verb::Mark`, so `spec::specified_cv` does not admit the
  program. The mark route reads the named verbs through
  `spec::mark_name` (a named `MARK`, `COMMIT`, `PRUNE` or `THEN`) and
  `spec::verb_kind_m`, which gives their kinds and is `verb_kind`
  elsewhere; `spec::specified_cm` admits the program.
- `btscope::verb_kind_x` still mirrors `verb_kind` (code 0 for a named
  verb); `btscope::mark_name_x` mirrors `mark_name`.
- `vm::bt::bt_scan` takes a mark-setting verb through `scan_mark`
  (refused in UTF mode), and refuses it beside a recursion condition or
  a recursion that `btrecurse::rec_alone_x` refuses (since BT-mark-rec,
  a `(*MARK:NAME)` beside recursion is taken), an
  `(*ACCEPT)`, a non-atomic lookaround, a variable-length lookbehind or
  scan_substring. A named `(*SKIP)` has no `mark_name` and no
  `verb_kind`; since BT-skipname `bt_scan` takes it
  through `scan_mark` beside a mark-setting verb with no lookaround
  (`spec_skw::sk_wt`'s program, `spec_csm::sk_csm`), and `btskipn`'s
  resume template searches the frames (section 3.3). Its not-found
  path still bails, and a name no `(*MARK)` has keeps the VM
  unless the program has one skip name (BT-skipname-ign). Since
  BT-skipname-nomark `bt_scan` takes it with no mark-setting
  verb too (still with no lookaround), on the mark route with the
  ignore template. A
  program whose runs keep bailing so has its code turned off
  (`vm::bt::note_skip`).

The VM already runs all of them (`vm::verbs`, design 4.3): `set_mark`
writes `MatchState::mark` (trailed, `Undo::Mark`) and the sticky
`MatchState::nomatch_mark`; `skip_name` and `skip_to` do the search.

## 2. Semantics the model must carry

These are the VM's rules, each pinned by upstream's testdata or a fuzz-found case.
The state model has to say each one, or refuse the program.

1. **Two marks.** A match reports the *current* mark: the last one set on
   the matching path, so backtracking past a mark undoes it (the trail).
   No match, `(*COMMIT)`, `(*PRUNE)` and `(*SKIP)` report the *no-match*
   mark: the last mark-setting verb run in any attempt of the call,
   which backtracking never undoes (`nomatch_mark`, cleared only by the
   driver once per call). testinput2 `/(*MARK:A)(*SKIP:B)(C|X)/mark` gives
   `MK: A` on `C` and `No match, mark = A` on `D`.
2. **Which verbs set it.** `(*MARK:N)`, `(*PRUNE:N)`, `(*THEN:N)` and
   `(*COMMIT:N)` set both marks; so do `(*ACCEPT:N)` and `(*FAIL:N)`
   through their `Mark`. `(*SKIP:N)` sets none. Named `(*PRUNE)`,
   `(*THEN)` and `(*COMMIT)` otherwise act as the unnamed ones.
3. **Assertions.** A positive assertion that holds keeps a mark set
   inside it (testinput1 `/^(?=a(*:M))aZ/mark` gives `MK: M`); a negative
   one discards it with its captures (`assert::discard`). A condition's
   assertion keeps it too (`/a(?(?=(*:2)b).)/mark`, `MK: 2`), but an
   assertion condition ended by `(*ACCEPT)` puts it back
   (`assert::put_back`'s `mark` argument is `condition && accept`). The
   no-match mark is set inside a negative assertion all the same.
4. **`(*SKIP:NAME)`'s search.** Backtracking onto it looks down the stack
   for the most recent `(*MARK)` frame whose name matches up to the first
   NUL; names of `(*PRUNE:N)` and `(*THEN:N)` do not count. A mark
   inside a finished atomic group or assertion is gone with its frames
   (testinput1 `/a(?>(*:X))(*SKIP:X)(*F)|(.)/` and the `(?=` form match at
   0; the plain group form matches at 1). So is a mark set in a finished
   iteration of a possessive group repeated without limit, upstream's
   `OP_BRAPOS`, whose `OP_KETRPOS` returns from each iteration and drops
   its frames. The VM keeps those frames (the group is an atomic
   group around a greedy loop), so in a pattern with a `(*SKIP:NAME)` the
   compiler ends each iteration of a `*+` or `++` group with an unnamed
   `(*MARK)` (`compile::mark_hider`, which no pattern gives), and that
   step makes the iteration's mark frames inert (`verbs::hide_marks`,
   down to the iteration's first frame: the loop's choice point resuming
   at the group's `AtomicEnd`, or the group's atomic frame). An inert
   mark frame backtracks on as an active one does. A `{n,}+` group with
   `n` from two is upstream's `n - 1` copies, whose marks stay, then
   `OP_BRAPOS`: a hider right after the group's `AtomicStart` (hiding
   nothing) marks the counted loop (`Compiler::possessive_start`), whose
   head then waits from `n - 1` on, so that iteration `n` starts with
   its choice point, which resumes at an exit check refusing fewer than
   `n` (`Repeat { n, n, exit: +2 }; Fail`), and whose end hides from
   the `n`th iteration on (`Compiler::loop_end_hidden`). The scan stops
   at a choice point resuming at that exit check too
   (`verbs::iteration_start`). Bounded `{n,m}+` and `?+` are upstream's
   `OP_ONCE`, whose marks stay. An open call stops the search
   (`SkipTo::Call`: the call fails, as for `(*PRUNE)`). Found, it acts as
   `(*SKIP)` at the mark's position, with the mark's frame as the start of
   the boundary scan (`verbs::boundary` from `at`).
5. **`(*SKIP:NAME)` with no mark.** Upstream re-runs the attempt ignoring
   that `(*SKIP:NAME)` and every earlier one. The VM re-runs it too once
   an earlier `(*SKIP:NAME)` of the attempt has acted (found its mark or
   an open call) and the attempt went on, its skip confined by a negative
   assertion or the call (`MatchState::skip_end`): the attempt ends with
   no match and `exec_attempt`, which every VM attempt goes through, runs
   it again at the same start with the ignore count (`exec::rerun`).
   Otherwise the re-run would
   take the same path up to the failing verb, so the VM makes those
   frames inert instead (`make_inert`). It counts them (`skip_count`, `skip_ignore`),
   carries the count into the next attempt after a forward `(*SKIP)`,
   and ends an attempt that will not be re-run, anchored or the
   last at its start (`MatchState::no_rerun`), with no match.
6. **Recursion.** A mark set inside a called group stays after the call
   returns (testinput1 `/(?(DEFINE)(a(*COMMIT:X)))(?1)b/` gives `MK: X`),
   while the call's captures are put back. The interpreter scopes a
   cutting verb in a self-recursion by group number, which ABI-036
   records as an upstream bug that cg-pcre2 does not copy.
7. **Start-of-match optimizations.** Skipped attempts run no verb, so
   `PCRE2_NO_START_OPTIMIZE` changes the no-match mark and the
   `(*SKIP:NAME)` ignore count (the fuzz-found case of the count after a
   forward `(*SKIP)` needs it). The census
   loader also drops the patterns between testinput1's `#pattern
   no_start_optimize` (line 6324) and `#pattern -no_start_optimize` (line
   6364), the named `(*ACCEPT:)`, `(*F:)` and `(*COMMIT:)` mark tests,
   since it skips any pattern carrying a modifier it does not know.

## 3. The design

### 3.1 The state model

- **`Config` gains `mark: int`**, the current mark: 0 for none, else a
  verb name index plus one (VS-mark built it so: an `Option<int>`
  field, or -1 for none, raised the backtracking proofs' rlimit use;
  VS4r). A `MatchState::mark` of `None` is 0, and
  `Some(n)` is `n + 1`. It is snapshotted with the rest of `Config` in
  every `ChoiceC`, which is the trail's semantics.
  - VS-mark built: `exec::start_config` with mark 0, as
    `exec::prepare` clears `state.mark`; `exec::Machine::config` with
    mark 0 for now; `state_step` and `ret_config` keeping `c.mark`;
    `mark: 0` in the 46 explicit literals of `vm/spec.rs`'s worked
    examples, and `mark: a.config().mark` in `vm/recurse.rs`'s
    `group_ended`. `undo_one` is unchanged, and `moved` and every `..c`
    update need nothing. `vm/ref_model.rs`'s `Config` is a separate
    executable struct, with no mark.
  - VS-mark-b built (VS4r2): `spec::undo_one`'s arm
    `Undo::Mark { old } => Config { mark: enc(old), .. }`, where `enc`
    maps `None` to 0 and `Some(n)` to `n + 1`, and
    `exec::Machine::config` reading `enc(state.mark)`.
- **The answer carries both marks.** `Ended::Match(Found)` has no mark,
  and `Found` is read by about 180 sites in 16 files. Two options:
  (a) widen `Ended` (the match's mark beside `Found`, the last mark beside
  the four other answers), with the mark-setting arm of `vm_run_cv`
  stamping its name on a non-match answer that has none yet, so the last
  mark needs no extra parameter on `vm_back_cv`; (b) a sibling run, as
  VS-verbs (VS4e) chose over widening `vm_run_c`. This note prefers
  (a): the stamp is local to one arm, and `spec::ended` (the image of
  `vm_run_c`) gives `None` marks, so `lemma_run_cv_c` stays one lemma.
  **Chosen: (b)** (VS-mark-b, VS4r2):
  `vm_run_cm`, `vm_back_cm` and `vm_rep_cm` answer `(Ended, MarkPair)`,
  and on a program with no mark-setting verb and no `(*SKIP:NAME)`
  (`no_skip_name`, added by VS-skipname, VS4r3) their `Ended` is
  `vm_run_cv`'s (`lemma_run_cm_cv`). Widening `Ended` would have changed
  the `Ended::Match(..)` patterns that other work in flight matched on
  mid-slice; the sibling changes none.
- **A verb kind for the mark.** `VerbKind` gains `Mark` (backtracking
  onto it goes on, as onto a `GroupEnd` marker). As built (VS4r2),
  `verb_kind` is unchanged, since native code reads it
  (`btscope::verb_kind_x`), and the sibling's `verb_kind_m` maps a
  named `Commit`, `Prune` or `Then` to the unnamed kind. `vk_code` gains
  code 7 in `btscope`, which `verb_kind` never gives.
- **Recursion.** The `GroupEnd` return's config keeps `c.mark` while it
  restores the slots (rule 2.6). This is proved: BT-mark-rec
  admits a `(*MARK:NAME)` beside recursion, with the run beside it
  `spec_csm_rv::lemma_run_csm_rv` (R14) and native code that
  keeps the mark word outside what a return restores
  (JIT1-bt-mark-rec). A named cutting verb beside
  recursion stays out (`btrecurse::rec_cut`, `lemma_rec_named`).

### 3.2 Native code and the `BtEntry` ABI

- **The current mark is one more variable**, after the match start, so
  the frame snapshot restores it exactly as the trail does, and its write
  charges the trail's bytes as `Undo::Mark` does (docs/jit.md 3.3). Its
  value, the name index, is a program data word, never an immediate
  (JS7), as a `RegSet`'s value is. No unset value is new: `B_UNSET`.
- **The no-match mark is a result word after the variables** (call it
  `B_LAST`), outside every snapshot. As built (BT-mark part 3, PR3) it is
  an input word too, not reset by the entry: `vm::bt::attempt_mark`
  writes the call's last mark (`MatchState::nomatch_mark`) into it before
  each attempt, as the VM carries its last mark across a call's attempts.
  Only programs with a mark get either word, so `V0`, the other
  programs' layout and golden.txt's existing rows do not move. `B_LAST`
  joins JS1's store range.
- **Statuses do not change** (docs/jit.md 3.2). `btcall::bt_marks` and
  `mark_words` read the two words beside `bt_found` and `verb_outcome`,
  and `vm::bt::attempt_mark` writes `MatchState::mark` on a match and
  `nomatch_mark` from `B_LAST` on a match or a no match. `attempt_in`'s
  postcondition `*final(state) == MatchState { bt, slots, ..*old(state) }`
  widens by those two fields for a program with a mark-setting verb
  only.
- **The C API does not change.** `pcre2_get_mark` reads
  `MatchData::mark`, which `capi::matching::record_match` sets from
  `MatchOutcome::mark` through `mark_ptr`; the driver fills that from the
  state on either path. Mark programs are verb programs (`Bt::looks`), so
  they stay off the native search (BT-F) and the lean entry (BT-E): the
  driver decides which attempts run (rule 2.7), and `vm::bt::lean_run`,
  which would have to set the mark itself, never sees them.
- **Templates.** `(*MARK:N)` is a `RegSet`-like store into the mark
  variable and `B_LAST`, then the push of an ordinary verb frame (the VM
  pushes one; the heap and match-limit figures must agree, and
  `(*SKIP:NAME)` searches these frames). A named cutting verb is the
  store, then its unnamed template. No new form, operand or checker fact
  is expected; x86-64 follows through the same operations.

### 3.3 `(*SKIP:NAME)` in native code

The names are known at compile time, so the search needs no string
compare: `btscope` computes, for each `(*SKIP:NAME)`, the set of `Mark`
sites whose names match up to NUL, by a verified loop over the program's
verb names (`verbs::c_name`'s spec). Its resume template scans down as the
existing verb scope scan does (docs/jit.md 3.5), each round a pop that
reads the site, until a site in the set; it then puts that frame back and
continues as the `(*SKIP)` resume of the mark's site, with the mark
frame's position in `B_END`. If the scan reaches the region's base, the
code **bails** (status 2): the VM re-runs the attempt and does rule 2.5.
`native_attempt` runs native code only when `MatchState::skip_ignore` is
0, since an earlier attempt's ignore count changes what the code does.
As built (VS-skipname, VS4r3), the state model's step
for a search that finds nothing ignores the verb and goes on
backtracking below it. That is libpcre2 10.49's answer (rule 2.5) only
in the programs the admission (`specified_sk`) takes: every
`(*SKIP:NAME)` names the same mark, so none below it can find one
either, and there is no lookaround and no recursion, so a search that
finds its mark ends the attempt and the first that finds nothing is the
first `(*SKIP:NAME)` backtracked onto. Upstream's re-run ignores the
first N `(*SKIP:NAME)`s it runs, by count, including one whose skip a
negative lookaround or an assertion condition confined, which is no
longer on the stack: `(?!(*:A)a(*SKIP:A)b|ac)a(?:c(*SKIP:A)z|c)` over
`ac` is no match in libpcre2 10.49, while going on below the second
`(*SKIP:A)` matches. `make_inert` cannot fix that, as the confined
`(*SKIP:A)`'s frame is gone, so the VM re-runs such an attempt
(`MatchState::skip_end`, `exec::rerun`, rule 2.5); in
the programs `specified_sk` takes no `(*SKIP:NAME)` acts and goes on, so
the not-found branch there is still `make_inert`'s, the state model's
step. A native attempt that bails there leaves that answer to the VM.
Landed as BT-skipname (JIT1-bt-skipname):
`btskipn::skipn_res_insns` is that resume template, the site set is the
layout's sites of `(*MARK)`s of the name, and a name with no such site is
refused (`skipn_ok`), as every backtrack into it would bail. A not-found
search over a non-empty site set still bails; a per-pattern switch
bounds its cost (`vm::bt::note_skip`, a window of 64 native
runs, off when more than one in two bailed, for the life of the code),
not a native not-found path. BT-skipname-hid (JIT1-bt-skipname-hid) is
the one native not-found path over a non-empty site set: with one
`(*SKIP:NAME)` outside every atomic group, every `(*MARK)` inside one and
no unnamed `(*SKIP)` (`btskipn::hid_of`), outside UTF mode and with no
recursion, its template (`btskipn::skips_insns`) bails at a frame whose
site is in the set and, with none, ignores the verb, as the not-found
branch does. The attempts upstream never re-runs stay on the VM there.
BT-skipname-ign
(JIT1-bt-skipname-ign) takes such a name in a program
whose `(*SKIP:NAME)`s all name one mark and with no unnamed `(*SKIP)`
(whose forward skip would carry the ignore count): its resume is a marker's,
`spec_csm::vm_back_csm` stepping the not-found search on below the frame
as this section's not-found branch does over the stack made inert
(`vm::spec_csn::lemma_inert_back`). An attempt the not-found branch
ends with no match (`no_rerun`) is the VM's (`vm::bt::attempt_in`).
Beside recursion (BT-skipname-rec), the spec slice gives `vm_back_csm`'s found
arm `spec::skip_next`'s cut: the boundary below the mark, which there
is the innermost open call below it, whose call fails (rule 2.6,
ABI-036); with no call open the attempt ends as before. Its not-found
arm then answered only with no recursion's instruction; since
JIT1-bt-skipname-ign-rec it answers beside
recursion too (on below the frame), and an empty site set takes the
ignore template's recursion form (`btskipn::skipir_insns`), whose scan
bails at a call's or a return's frame, where the search is `Call`.
The second slice (JIT1-bt-skipname-rec) gives
the resume template a recursion arm: its scan bails on a frame whose
site is a call's or a return's (where `spec::skip_search` meets an
open call before any mark), and on a find it branches to BT-recurse-v's
cut (`btsim::vrec_insns`), which fails the innermost call open below
the mark or, with none open, ends the attempt as `Skip` at the mark's
position.

## 4. The slices

Each is sized as the recent pairs (VS-accept-c then BT-accept-rec,
VS-X then VS-X-b): a VS step in the state model, then a BT template.

| # | slice | what it does | moves (official census) | moves (whole files) |
|---|---|---|---:|---:|
| 1 | VS-mark (VS4r) | `Config::mark` and the lemmas that show each step preserves it; nothing else | 0 | 0 |
| 2 | VS-mark-b | the stamped answer, `VerbKind::Mark`, the step in `vm_run_cv`; `specified_cv` admits mark-setting verbs outside recursion; the VM's `verbs::step` mark path and `assert::put_back`'s mark proved against it | 0 | 0 |
| 3 | BT-mark (JIT1-btmark3) | the mark variable, `B_LAST`, the templates, the route | 1 | 60 |
| 4 | VS-skipname (VS4r3) | `(*SKIP:NAME)`'s search as a spec step and its admission, not-found ignores the verb | 0 | 0 |
| 5 | BT-skipname (JIT1-bt-skipname) | the site sets, the scan template, the bail, the `skip_ignore` route | 14 | 40 |

Slice 1 is kept mechanical on purpose. Every lemma that builds a `Config`
literal changes, and every branch working in `vm/spec.rs` has to rebase over
it, so it adds the field and its preserves only and should land quickly.
Before it is pushed, its files and the approximate number of lemma sites
are announced to the other work in flight. Everything with meaning (the stamped
answer, the step, the admission) is slice 2.

Order: these slices start after the `\R` work is open.

**No rlimit rises.** No slice raises a proof's rlimit. Where the
wider `Config` or a new step pushes a proof towards its limit, the lemma
is split or the new step is made opaque (`#[verifier::opaque]`, revealed
only where it is used), as the existing families do.

**Mark tests.** Each BT slice's differential tests compare
`pcre2_get_mark` on every result, both match and no match, against the
VM, and the slice's evidence says so (section 6).

### 4.1 Files each slice touches

Shared across owners: `vm/spec.rs`, `vm/exec.rs`, `vm/bt.rs`,
`linear/native/btsim.rs`, `btvalidate.rs`, `btcert.rs`, `btlowered.rs`,
`btemit` (x86-64), `bttests.rs`, `golden.txt`, `docs/jit.md`, the
project's state notes and the proof coverage figures. `vm/prog.rs` is a
shared contract file; no slice here changes
it: the names stay in the program's verb-name table and the site sets
are computed in `btscope`.

1. **VS-mark** (built): `vm/spec.rs` (`Config`, its literals,
   `same_state` and the preserves), `vm/exec.rs` (`Machine::config`,
   `start_config`, a hint in `undo_to`), `vm/recurse.rs`
   (`group_ended`'s literal); theorem VS4r (VS4q is VS-R's).
   `vm/ref_model.rs`, `vm/witness.rs`, `btaccept.rs` and `btgroup.rs`
   needed nothing.
2. **VS-mark-b:** `vm/spec.rs` (`undo_one`'s `Undo::Mark` arm, `Ended`, `ended`, `VerbKind`,
   `verb_kind` and its admission, the `Inst::Verb` arm of `vm_run_cv`,
   `lemma_run_cv_c`, `specified_cv`), `vm/exec.rs`
   (`lemma_ran_c_of_cv`, `Machine::config` reading `state.mark`),
   `btscope::vk_code`,
   `vm/verbs.rs` (`step`'s contract over `set_mark` and `push`),
   `vm/assert.rs` (`put_back`, `discard`), `vm/exec.rs`
   (`attempt_ran_cv`). As built (VS4r2): `vm/spec.rs` (`enc`,
   `undo_one`, `VerbKind`, `accept_look`'s condition arm and the sibling run
   with its admission, `specified_cm`, in place of `Ended`, `ended`,
   `vm_run_cv`'s arm and `specified_cv`), `vm/exec.rs` (`Machine::config`
   and the writers' contracts), `vm/assert.rs` (`put_back`'s `start_put`,
   `cond_ended`, `accept_ended`), `vm/recurse.rs` and `vm/witness.rs`
   (contracts and one proof), `btscope::vk_code`, `vm/verbs.rs`
   (`set_mark`). Part 2 (VS4r2, statements 11 to 14) built
   `step`'s named path (`verbs::mark_pushed`, `exec::lemma_turn_mark`),
   `backtrack` over the sibling's verb kinds (`verbs::verb_backed_m`),
   `discard`'s mark (`assert::lemma_discarded_mark`) and the sibling's
   one-step lemmas (`spec::lemma_run_cm_mark`, `lemma_back_cm_mark`,
   `lemma_back_cm_cut`). Part 2b (VS4r2, statements 15 to 19) built
   the pieces of the induction over the sibling, apart from `run_inv_c`:
   `mark_ok` and `groups::frames_g` take a mark-setting verb's choice
   point (`spec::verb_ok_m`), every turn lemma but a recursion's states
   its step over the sibling (`exec::turned_m`), `exec::lemma_back_verb_m`
   joins `verb_backed_m` to the sibling's backtracking, and
   `exec::run_inv_m`, `back_inv_m`, their turns and `attempt_ran_cm`
   are proved. Part 2c (VS4r2, statement 20) built the machine
   keeping `nomatch_mark`: `Machine::kept_core` and `kept_core_walk`
   keep it, and only a step at a verb that writes it
   (`spec::sets_mark`) may change it (`kept_core_rr`). Parts 2d to 2g
   (statements 21 to 29) wired `run_inv_m` into `Machine::run` and
   admitted `specified_cm` programs, so `run_attempt` answers by
   `vm_run_cm`. Part 2h (statements 30 to 33) carries that answer
   through `exec_inner`, `exec_attempt`, `exec_with` (`with_ran_cm`) and
   the driver's attempt (`Attempt::ran_cm`), from the last mark the
   search carries into each attempt.
3. **BT-mark:** `linear/native/btscope.rs` (`verb_kind_x`), `btenc.rs`
   (the variable count, `B_LAST` past the variables), `btsim.rs`
   (`verb_insns`, a mark template), `btverb.rs`, `btvalidate.rs`,
   `btcert.rs`, `btlowered.rs`, `btcall.rs` (`bt_found`, `verb_outcome`,
   `ends_cv`), `vm/bt.rs` (`bt_scan`'s verb arm, `native_attempt`),
   `bttests.rs` (census comment, differential tests), `golden.txt`,
   `docs/jit.md` 3.2, 3.5, 3.10 and 3.12.
   Part 1 as built (VS-csm): `vm/spec_csm.rs`'s `vm_run_csm`,
   `vm_run_cs` with the mark-setting verbs and the answer's marks, is
   `vm_run_cm` from the attempt's start in a program with no
   `(*SKIP:NAME)` (`lemma_run_csm_start`, `no_skip_name`) and
   `vm_run_cs` on a program with no mark-setting verb (`lemma_run_csm_cs`).
   Part 2 as built (JIT1-bt-mark-layout): the layout's `mark`
   flag, the mark variable at `V0 + NS + NR + 1` and `B_LAST` at
   `V0 + NV` for a marked layout, the match start at `V0 + NS + NR` in
   every one, behind a gate (`!l.mark` in `btsim::bt_code_u`,
   `btemit::laid` and `BtPlan`'s invariant) no layout passes yet; and
   `btscope`'s `ctx_marks`, with a witness for `lemma_run_csm_start`'s
   premises (`btscope::lemma_mark_example_csm`).
   Part 3's first step as built (JIT1-btmark3): the
   native relation stands for `vm_run_csm` from the search's last mark
   (`btsim::BMem::last`), through `btnative`'s aliases; `rel_core` keeps
   `B_LAST` in a layout with the mark's words, and `Nx::HeadM` lands
   with another last mark. The gate stays, so no code changes.
4. **VS-skipname:** `vm/spec.rs` (a search over `ChoiceC::Verb` marks
   stopping at `ChoiceC::Rec`, in `vm_back_cv`), `vm/verbs.rs`
   (`skip_to`, `skip_name`'s found branch).
   As built, first part (VS4r3): `vm/spec.rs`
   (`skip_named`, `mark_only`, `c_len`, `names_match`, `skip_search`,
   `skip_next`, the step in `vm_run_cm` and `vm_back_cm` rather than
   `vm_back_cv`, `no_mark`, `specified_sk` with `no_look`, three worked
   examples on compiler-checked programs and the counterexample
   `no_look` keeps out),
   `vm/verbs.rs` (`role`, `verb_name`, `frame_skip`, `skip_to`,
   `boundary` from below any frame, `skip_name`, `backtrack`, `step`),
   `vm/exec.rs` (`lemma_back_skip_m`, `lemma_ran_cv_of_cm`'s premise). The
   machine's run on `specified_sk` programs, with the not-found branch
   (`make_inert`, `skip_ignore`, `no_rerun`), is left.
   As built, second part (VS4r3, Part 2): `vm/spec.rs` (one step of
   statement 6's argument, `lemma_skip_inert`, `inert_pc`, `inert_at`, `inert_ch`, `inert_c`, the not-found
   arm over `inert_c`, the inert arm of `vm_back_cm`, `verb_pc`,
   `snap_mark` and `lift_frame` for an inert frame, `verb_ok_m` with the
   named SKIP's kinds), `vm/verbs.rs` (`INERT` crate-visible,
   `verb_frame_ok` in `verb_frames` and `verbs_named`, `inert_of`,
   `skip_unfound`, `make_inert`, `skip_name`, `backtrack`, `role`, `step`
   past the ignored ones, `lemma_inert_snaps`,
   `lemma_skip_unfound_snaps`), `vm/assert.rs` (`frames_g` takes a named
   SKIP's frame), `vm/exec.rs` (`lemma_back_unfound_m`,
   `lemma_back_inert_m`, `lemma_turn_skip`, `lemma_skip_inv_m`, and the
   frames' lemmas). Moving `Machine::run` and `Machine::backtrack` to
   `specified_sk`, the in-attempt `skip_ignore` invariant and the
   `no_rerun` answer are left.
   As built, third part (VS4r3, Part 3): `vm/spec.rs`
   (`lemma_skip_inert_eq`: over `inert_c` of a not-found search's stack
   the run with marks answers as over the stack itself, by `sk_rel` and
   induction on fuel).
5. **BT-skipname:** `btscope.rs` (the site sets), `btsim.rs` (the scan),
   `btverb.rs`, `btcert.rs`, `btlowered.rs`, `vm/bt.rs`
   (`native_attempt`'s `skip_ignore` test), `bttests.rs`, `golden.txt`,
   `docs/jit.md`.

## 5. The programs each slice moves

Measured with `bt_census` at 3a9ed33d. The official census (testinput 1,
2, 4, 5 with only the `imsx`, `utf` and `ucp` modifiers) counts the `Verb`
family alone in 13 testinput1 programs and 5 testinput2 programs, and 2
more under `Look+Verb`. testinput4 has one `ScriptRun+Verb` (UTF) and 5
none. The "whole files" column feeds every single-line pattern of the two
files through `CENSUS_PATTERNS`, including testinput1's
`no_start_optimize` block (lines 6324 to 6364) and patterns whose other modifiers (`mark`, `aftertext`, `g`,
`replace=`) do not change the program; pcre2test shows a mark only under
`/mark`, so the official census misses most mark tests. Counts are of
distinct patterns.

**BT-mark (with VS-mark, VS-mark-b).** Official: 1, testinput2
`(*:pear)apple`. Whole files: testinput1 34, testinput2 26, among them
`(*MARK:A)(*PRUNE:B)(C|X)`, `^(A(*THEN:A)B|C(*THEN:B)D)`,
`(?=a(*:x))(?!a(*:y)c)`, `^(?!(*:M)b)aZ`, `(?<=a(*:N)b)c`,
`a(?(?=(*:2)b).)`, `(?>a(*:aa))b|ac`, `a(*COMMIT:X)b`, `a(*F:X)b`,
`(*:pear)apple|(*:orange)lemon|(*:strawberry)blackberry`, and the three
`(*ACCEPT:N)` ones, `a(*ACCEPT:X)b`, `(?=a(*ACCEPT:QQ)bc)axyz` and
`a(*ACCEPT:XX)??bc`. None needs anything else the census names; the
layout's limits (`MAX_SITES`, `MAX_VARS`) are checked only once the verb
is taken, so the PR's census confirms the figure.

**BT-skipname (with VS-skipname).** Official: 14, all of testinput1's 13
(`aaaaa(*SKIP:N)(*PRUNE)b|a+c`, `aaaa(*:N)a(*SKIP:N)(*PRUNE)b|a+c`,
`aaaaa(*:m)(*PRUNE:m)(*SKIP:m)m|a+`, `a(*MARK:A)aa(*MARK:A)a(*SKIP:A)b|a+c`,
`a(?=.(*:X))(*SKIP:X)(*F)|(.)`, ...) and testinput2's
`((*MARK:A))++a(*SKIP:B)b`. Whole files: testinput1 32, testinput2 8 (the
`(^aa(*MARK:X)a(*SKIP:X)c|(?!^)a+b)` family, `(*:A)A+(*SKIP:A)(B|Z)`).
Of the official 14, 4 never set the name they skip to
(`aaaaa(*SKIP:N)...`, `aaaaa(*:n)(*PRUNE:m)(*SKIP:m)...`,
`aaa(*PRUNE:A)a(*SKIP:A)...`, `((*MARK:A))++a(*SKIP:B)b`) and 2 set it
only where the search cannot see it (inside `(?=` and `(?>`). Those 6 take
native code but bail whenever backtracking reaches the `(*SKIP:NAME)`;
whole files, 17 of the 40 never set the name.

**Stays refused.**

- Beside recursion, 2 official (testinput2
  `(?:(a(*MARK:X)a+(*SKIP:X)b)){0}(?:(?1)|aac)`,
  `0(?0)|(1)(*THEN)(*SKIP:0)(*FAIL)`); whole files testinput1 6
  (`(?(DEFINE)(a(*COMMIT:X)))(?1)b`, `(?(DEFINE)(a(*ACCEPT:X)))(?1)b`,
  and the `PRUNE`, `THEN`, `SKIP` forms of `(*:m(m)(?&y)(?(DEFINE)(?<y>b))`),
  testinput2 3. BT-mark-rec moved the `(*MARK:NAME)` ones to
  native code: testinput2's `(?>this line\s*((?R)|)(*MARK:A))` and
  testinput1's `(*:m(m)(?&y)(?(DEFINE)(?<y>b))`. BT-skipname-rec's
  native slice
  moved testinput2's `(?:(a(*MARK:X)a+(*SKIP:X)b)){0}(?:(?1)|aac)`
  (testinput2 248 to 249 native, 22 to 21 refused);
  `0(?0)|(1)(*THEN)(*SKIP:0)(*FAIL)` stays: it has no `(*MARK:0)`.
  Since JIT1-bt-skipname-ign-rec an empty
  site set is taken beside recursion too (its scan bails at a call's or
  a return's frame), and that program stays only for its scoped
  `(*THEN)` beside recursion next to a named verb
  (`btrecurse::rt_ok_x` takes no named verb).
- Inside `(*scan_substring:`, 2 official (the `(abc)(def)(*scs:` pair),
  whole files 6: family J of the census study, a larger project.
- With a callout, 1 whole-file (`(*MARK:>\x00<).(?C1).`).
- UTF mode: every verb is refused there (`bt_scan`'s `verb ==> !p.utf`);
  testinput4's one program stays.

## 6. Risk

- **Upstream's own history.** Marks and `(*SKIP:NAME)` are where
  cg-pcre2's VM needed the most fuzz-found fixes: the ignore count
  across a forward `(*SKIP)`, no re-run of an anchored attempt and no
  mark after it, names to NUL, verbs in a self-recursion (ABI-036), and
  the mark after errors (ABI-050, one case of which was still open when
  this note was written). `(*ACCEPT)` reached through a call
  into an assertion leaks an internal code upstream (ABI-018),
  which BT-accept-rec keeps refused; a named `(*ACCEPT)` there stays
  refused with it. Each case is an argument for the bail in 3.3 and for
  leaving recursion out.
- **Two marks, two lifetimes.** The current mark is restored by
  backtracking and the no-match mark is not. Snapshotting the second by
  mistake gives the wrong mark only on no match, which differential tests
  over matches alone miss. The tests must compare `pcre2_get_mark` on
  every result, as the conformance suite's `MK:` and `No match, mark =`
  lines do.
- **Recursion returns** restore variables. Marks beside recursion
  (BT-mark-rec) need the return template (`btrecurse`, each
  return restoring every variable) to leave the mark variable alone, or
  `(?(DEFINE)(a(*MARK:X)))(?1)b` loses `MK: X`. As built, the mark word
  sits below the call link's, outside `btrecurse::ret_vars`; capi's
  `mark_route_reports_the_match_paths_mark` pins that pattern in native
  code.
- **The proof's size.** The `Config` field reaches every lemma that
  builds a `Config` literal; VS-mark is mechanical but wide. It stays
  under the existing limits: no proof's rlimit rises; a proof that
  grows past its limit is split, or the new step is made opaque.
- **All parallel work rebases over VS-mark.** Every branch working in
  `vm/spec.rs` meets the new field. VS-mark announces its files and lemma sites before
  it is pushed, carries no logic, and lands quickly.
- **Cost.** Programs with no mark get no new word and no new code. A
  mark program's frames grow by one word. No bench row has a mark today;
  BT-mark should add one (php's `preg_match` reads the mark) and record
  its cost as accepted under the project's coverage-first rule.

## 7. Recommendation

After the `\R` work is open, start with **VS-mark**,
then VS-mark-b and BT-mark. It moves only 1
official program, but 60 of the two files' patterns, it is the form
consumers use (alternatives tagged with `(*:NAME)`), and BT-skipname
cannot exist without it: the search needs mark frames and the current
mark. BT-skipname follows and moves the 14 official programs. Keep
refused, each with a `TODO` naming its follow-up: mark-setting verbs
beside recursion (rule 2.6, ABI-036; `(*MARK:NAME)` landed in
BT-mark-rec, and the named cutting verbs stay refused), `(*SKIP:NAME)`'s
not-found path in native code (it bails, and `note_skip` turns code off
whose runs keep bailing; the found path landed in BT-skipname), named
verbs in UTF mode, inside
`(*scan_substring:`, and beside callouts.
