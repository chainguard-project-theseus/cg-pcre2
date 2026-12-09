# The JIT (aarch64 and x86-64): design

This is the design of cg-pcre2's native code: what it runs, the ABIs, the instruction subset, the
templates, and why each piece is built as it is. Code comments cite its sections. The theorems
and the seams are JIT1 and its later statements (the dense tables' DN1), whose proofs live in
the crates' source. The C API's behaviour is in [design 4.7](design.md). Each module's
own doc comment describes it as built, in more detail.

## 1. Overview

- **Where.** Native code exists on aarch64 (Linux, and macOS for development, `MAP_JIT`) and
  on x86-64 Linux on a processor with BMI1 (the C API's `x86-jit` feature, on by default;
  `--no-default-features --features jit` builds without it). It is built only for 8-bit patterns. On another architecture, under Miri, without
  the C API's `jit` feature, or on a host that refuses executable memory, `pcre2_jit_compile`
  still returns 0 and the matcher runs (JS8). `PCRE2_CONFIG_JITTARGET` says which build this is.
- **What.** There are two profiles of one instruction model (S-jit-2, `check::step`):
  - the **linear profile** (section 2): a one-pass table (OP1) or a dense DFA's forward table
    (DN1), lowered to an architecture-neutral `Program` and encoded from it: anchored code, and
    JF1's unanchored find code;
  - the **backtracking profile** (section 3): a VM program (`vm::Program`), one template per VM
    instruction, answering as the VM spec's state-model run `vm_run_c`.
- **When.** `pcre2_jit_compile` builds nothing: it records the mapper. The calls that need code
  make it (design 4.7: the one-pass entry's window, the dense tier's cost rule, the backtracking
  JIT's make gate, once a pattern's VM calls have done `vm::bt::MAKE_WORK` units of work, 3.7).
- **Proved, not checked.** Every mapped word comes from an emitter whose postcondition proves
  what the checker would establish: the operand table, memory safety (JS1), bounded steps (JS2),
  the answer (JS3; JS3' for the backtracking profile; JS4 for the linear profile's lowering) and
  what a pattern can put in the words (JS7). A type carries the proof (`Encoded`, `EncodedFind`,
  `btcall::BtEncoded`), and the C API maps only that type, with no check at runtime (JS5). The
  checkers (`check_program`, `check_find_program`, `check_bt_program`) run only in tests, as
  oracles.
- **Leaf code.** The code never names `sp`, makes no call and has no indirect branch but its
  `ret`. Nothing is set up per call.
- **Mapping.** Each pattern's code is its own mapping: read-write, copy, cache maintenance, then
  read-execute, never both (`exec.rs`, S-jit-3).

## 2. The linear profile

### 2.1 The program

`linear::native::lower` turns a one-pass table into a `Program`: one `Block` per table state,
each a fixed sequence of OP1's frozen operations (`run`, `step`, `record`, `dead`, `looks`,
`save`, `advance`, `end`). `interpret` is its meaning, and JS4 proves that it answers as the
table. `lower_dense` lowers a dense DFA's forward table to the same `Program` (DN1). The
encoders, the checker and the mapping see only the program, so a table kind added later needs
no new trust.

### 2.2 The frozen subset

The code uses a fixed set of aarch64 forms: `check::Insn`, with the encodings `check::enc` and
the operand table `check::wf` (`wf_bt` for the backtracking profile). The subset is frozen
for the checker: a new form is a change to the trusted model (S-jit-2). Such a change also needs
the encoding's test against the platform assembler (`encodings_are_the_assembler_s`) and the
form's co-simulation on the hardware (`exec::cosim_tests`).

- **Scalar forms:** `b`, `b.cond` (`eq`, `ne`, `hs`, `lo`; `hi` and `ls` in the backtracking
  profile), `cbz`/`cbnz`, `cmp`, `ldrb` of the subject and of a table, `ldr`/`str` of a slot,
  `add`/`sub` of the position, `movz`, `mov`, `bti c` and `ret`; in the backtracking profile
  also `and x9, x16, #7`, the call link's alignment test before `cbnz x9` (BT-link S0).
- **Vector forms** (a 16-unit run over a range class): `ldr q`, `sub`, `cmhs`, `cmhi`, `orr`,
  `and`, `umaxv`, `shrn`, `fmov`, `rbit` and `clz`. Their meaning is `vsim` and `lanes`.
- **The find program's forms** (JF1): `cmn x6, #1`, `mov x12, x2`, `mov x2, x12`,
  `movz w13, #k`, `sub w13, w13, #1`, `cbz`/`cbnz w13`, and the path stores of x6 and x12.

Why a frozen subset:
- the decoder (`check::decode`) is small and proved against `enc`;
- the model is one function, `check::step`, whose executable copy (`scalar::step_x`) is proved
  equal and co-simulated;
- JS7 can say exactly which fields a pattern reaches (`templates`).

### 2.3 The ABI (`Entry`)

```
extern "C" fn(subject: *const u8, len: usize, at: usize, out: *mut usize, path: *mut usize,
              classes: *const u8, found: usize, word: *const u8) -> usize
```

| register | holds |
|---|---|
| x0 | the subject; on return, the match's end, or `usize::MAX` for none |
| x1 | the length |
| x2 | the position |
| x3, x4 | the output and path slot arrays (16 or 32 slots, the program's width) |
| x5 | the class table (unit to class) |
| x6 | the last match's end (a find program's try end) |
| x7 | the word table (`CODE_DATA`): `\b`'s word units, then the vector runs' splatted bounds |
| w8 | "this step recorded" |
| w9 | the unit's class |
| x10, x11 | scratch |
| x12, w13 | a find program's try start and tries left (at most `KMAX`) |

- A subject load at x2 follows `cmp x2, x1; b.hs` on its path, and a load at x2 - 1 follows
  `cbz x2` not taken.
- The checker never lets the code write x1, x3, x4, x5 or x7, and x0 only with the answer
  before the `ret` (`mov x0, x6`).

### 2.4 Templates

`emit::plan` lays the code out from each block's size, in instructions, before any word is
written. Then each block is emitted from its template:
- the class dispatch: a search tree over runs of classes with one target, or an equality chain
  when all but a few classes share one (`dispatch`);
- the vector run, where the block's run is a range class (statement 8; the scalar gate first);
- the records, the saves and the advance (`add x2, x2, #1; b head`).

Why it is built this way:
- **A unit of the pattern reaches a word only as a vector constant's offset, or as the line
  anchors' newline immediate.** Everything else the pattern decides is a class index, or a branch
  target (JS7). A pattern cannot choose an instruction.
- **Every back edge advances the position after a bound check.** So JS2's bound is
  `(KMAX + 1) * (n(len - at) + 3n + 2)` for code of `n` words. JF1's one backward move
  (`mov x2, x12`) is paid from the tries left.

The find program (JF1, statement 9) wraps the anchored blocks in a driver:
- `bti c`, `movz w13`;
- the start scan, the start-of-line gate, the try, the gate's skip;
- the try's end and the three returns.

### 2.5 The neutral layer

A second architecture shares the proofs above the instruction model through a neutral layer
(`op`): operations with a meaning of their own (`op::nstep`), and, per architecture, a lowering
into its machine instructions with a proved refinement of that meaning per operation.

Both profiles share it: one operation enum (`op::Op`), one meaning (`op::nstep`, with each
profile's memory in `op::lin` and `op::bt`), one per-operation length table (`op::alen`), one
flags rule and one register map type (`op::regs`), with an operand table and a register file
per profile. What is proved per operation, for aarch64:

| operations | aarch64 words | refinement |
|---|---|---|
| every operation of one word (scalar, branch, load, store, the single vector forms) | its one instruction (`op::a64`) | `op::lemma_a64_step`; with memory `op::lin::lemma_a64_step_c`, `op::bt::lemma_a64_step_b` |
| `VRange`, `VMaskNarrow`, `VFirst` (`op::multi`) | two or three (`op::a64s`) | `op::lemma_a64_steps`, `op::lin::lemma_a64_steps_c`, `op::bt::lemma_a64_steps_b` |
| a sequence, placed (`op::a64_placed`) | each operation's words at its `op::pos` | `op::lemma_a64_run`, `op::lin::lemma_a64_exec_c`, `op::bt::lemma_a64_exec_b` |
| any operation, registers through the map | as above | `op::regs::lemma_a64_step_map`, `lemma_a64_steps_map` |

The JIT's theorems (JS1, JS2, JS3, JF1, JS3') are stated over the operations and derived from
the aarch64 ones through the run equalities (the transport, below); the emitters build the
operations and state every premise those theorems take.

- **An operation** is a straight-line template with no internal back edge. Its register fields
  name virtual registers; its branch fields are offsets in operations.
- **The aarch64 lowering** (`op::a64s`) is the identity for every operation but three: each is
  one instruction of the frozen subset, so S-jit-2 stays `check::step`, one row per machine
  instruction. `op::lemma_a64_step` proves that each instruction does what its operation's
  neutral meaning says. The neutral meaning is written from its own body and names no
  architecture's model.
- **The vector operations of more than one word** (`op::multi`) are a range's test
  (`VRange`: `sub`, `cmhs` or `cmhi`, and past the first range `orr` or `and`), the mask to
  scratch, four bits an element (`VMaskNarrow`: `shrn; fmov x10`), and the first marked element
  (`VFirst`: `rbit; clz; add x2, x2, x10, lsr #2`). Both profiles' scans have one mask
  operation: the any test is `cbnz x10` on it (`vsim::lemma_packed_zero`: zero exactly when no
  element is marked), and `VFirst` counts from it. None branches, loads, stores or
  writes the flags, so every branch is an operation of its own and lands on an operation's
  first word. Their meaning is the composition of the element functions their words apply
  (`op::lin::nrange_lanes`, for both profiles), and `op::lemma_a64_steps`,
  `op::lin::lemma_a64_steps_c` and `op::bt::lemma_a64_steps_b` prove the words, run in turn,
  are the operation. The single-instruction vector operations stay in the enum, so every
  instruction of the subset still lifts to an operation (`op::lift`) and JS3' over the
  operations keeps its proof; the emitters build these three instead of them.
- **The profiles' memory** (`op::lin::nstep_c`, `op::bt::nstep_b`) is the neutral meaning with
  the loads, stores and vector elements `sim::step_c` and `btsim::step_b` give the instructions,
  again from its own body. The backtracking meaning is defined exactly on the backtracking
  profile: `op::bt::nbt` (every word of the operation's aarch64 lowering is of `check::wf_bt`)
  is its domain, and `op::bt::lemma_nstep_b_dom` proves `nstep_b` has a result exactly for an
  operation of the profile that does not return. A form `btsim` does not model (the word-table
  vector load, the linear profile's slot stores and path loads, and the vector forms `wf_bt`
  does not admit) has no meaning there, rather than one that leaves the registers and memory
  as they were, so a lowering proved against `nstep_b` inherits no claim about it. Each bt
  theorem's premises already ask `wf_bt` of every word, so the bt refinements
  (`lemma_a64_step_b`, `lemma_a64_steps_b`, `lemma_placed_op_b`) ask `nbt` of their operation,
  and the run equality `lemma_a64_exec_b` needs nothing more: an operation with a meaning is
  of the profile. `lemma_a64_exec_c` and `lemma_a64_exec_b` prove the lowered code's
  run is the operations' run, state for state, and `op::lemma_a64_run` the same for the
  checker's `check::run`.
- **The theorems over the operations are transported, not re-proved.** `op::lin` states JS3
  (`lemma_native`), JF1 (`lemma_native_find`), JS1 (`lemma_cert_safe`) and JS2
  (`lemma_cert_steps`) for operations whose aarch64 lowering is the code the aarch64 theorem
  is about, and `op::bt` states JS3' (`lemma_bt_native`, `lemma_bt_kept`, over `nbt_ran`, the
  operations' run of a call), JS1 and JS2. Each is the aarch64 theorem read through the
  run equality, so another architecture needs only its own lowering's refinement of the
  operations to reach them.
- **The linear emitters build operations.** `emit`, `emit::find`, `dispatch` and `validate`'s
  template generators push operations into an `op::Ops`, a slot a word: a vector operation of
  more than one word (`Ops::push_v`; the scan's ranges, its any test and its found path) fills
  its words' slots, the first with the operation and each later one with that word's lift.
  Their proofs read it as its aarch64 lowering (its view, each slot's `op::a64`), so their
  postconditions about the code are unchanged. `emit::encode` and `emit::encode_find` lower and
  encode each slot in the one pass that makes the words (`Ops::words`), and return with the
  code the operations they built, read back from the slots (`Ops::ops`, `op::link::gops`) with
  each branch relinked from words to operations (`op::link::relink`): the operations
  `op::lin`'s theorems are about (`op::link::lemma_relink`).
- **So does the backtracking emitter.** `btvalidate`'s template builders (`tmpl_b`, `resume_b`,
  `back_b` and the pieces they call) and `btemit` push operations into an `op::Ops` the same
  way, the scans' vector operations through `Ops::push_v`; `btemit::emit` encodes them through
  `Ops::words` and returns with the code the operations they built, relinked, whose placed code
  the words encode: the operations `op::bt`'s theorems (JS3', JS1, JS2) are about. `btvalidate::validate_bt` still reads the decoded instructions and compares them with
  the builders' operations through `validate::at_ops_exec`. `btenc`, the reference encoder the
  emitter's words are tested against, assembles words directly and is unchanged.
- **Branch fields count operations; the lowering places them.** `op::alen` is the per-operation
  length table (aarch64 words an operation lowers to: two or three for the vector operations
  above, one for every other) and `op::pos` an operation's first word. `op::a64_placed` lowers
  each operation at its word (`op::a64_ats`), a branch's field the distance in words to its
  target operation's word, which must fit the field (`op::nwf_code`: `op::nwf` and
  `op::nfits`). The transport runs the placed code from an operation's word: `op::lemma_a64_run`
  through the words of the operations the neutral run takes, each reading its operation's value
  (`op::wvs`), and `lemma_a64_exec_c`, `lemma_a64_exec_b` through their words
  (`wsteps_c`, `wsteps_b`), each finding the state at its operation's word (`op::at_word`).
  `op::lin::lemma_exec_c_back` goes the other way: every state the placed run reaches is an
  operation's, or within a vector operation's words, where no `ret` is, so JS3 and JF1 read
  the return at an operation. The theorems above take the placed code and `nwf_code` as their
  premises, which `emit::encode`, `emit::encode_find` and `btemit::emit` state of their
  operations; for operations of one word each the placed code is each operation lowered on its
  own (`op::lemma_a64_placed`). JS1 holds the facts of an operation's first word and JS2 counts
  the placed code's words (`op::wlen`). The layouts (`emit::layout`, `emit::find`'s,
  `btvalidate::layout_e`) count words, as the machine does, and the emitters' branches are word
  distances; the relink (`op::link::relink`) gives each the operations to the operation that
  starts at its word target (`op::link::oat`), and `op::link::lemma_relink` proves the relinked
  operations, placed, are the code. That needs every branch to go to an operation's first word:
  the flags proofs show each goes to an `op::land`, which is none of a vector operation's later
  words (`op::a64_inner`, `op::link::lemma_first`).
- **The flags rule.** A `Br` reads the flags, which only the compares and the charges write
  (`op::nsets`, complete by `op::lemma_nsets`); every other operation may clobber them on some
  architecture, so they are live only from a writer through `Br`s alone (`op::nlive_after`).
  `op::nflags_ok` is the rule over code: each `Br` comes after a writer with only `Br`s
  between, and no branch goes to a `Br`. Under it every `Br` a run reaches reads live flags
  (`op::lemma_flags_live`, `op::lin::lemma_flags_live_c`, `op::bt::lemma_flags_live_b`), so an
  architecture's lowering need keep the flags equal only while live; aarch64's keeps them
  always. The emitters prove it of their code: `emit::encode`, `emit::encode_find` and
  `btemit::emit` ensure `op::nflags_ok` of the operations they build, from `op::aflags_ok`, the
  rule read one instruction at a time on the lowering (`op::link::lemma_relink`), which
  `emit::flags` (anchored and find code) and `btemit::flags` prove template by template from
  the code the layouts place; there a branch goes to an `op::land`, no `b.cond` and no vector
  operation's later word. The golden test checks it too, on the decoded words grouped into
  operations.
- **Virtual registers and the register map.** An operation's register fields are virtual
  registers (`op::VReg`), indices into the neutral register file. Each profile uses a file of
  its own (`op::regs::nregs`: x0-x13 linear, as in 2.3; x0-x17 backtracking, as in 3.2), and
  names its hot registers, which every architecture keeps in machine registers
  (`op::regs::hot`); the rest may live in spill slots. An architecture's register map
  (`op::regs::map_ok`) gives each virtual register of the file a location of its own, a machine
  register or a spill slot (`op::regs::Loc`), and its lowering is proved against the registers
  through it (`op::regs::regs_rel`). The neutral meaning reads and writes only the general
  registers an operation names (`op::regs::ntop`; `lemma_nstep_agree`, with the profiles'
  memory `lemma_nstep_c_agree` and `lemma_nstep_b_agree`), and the emitters' operations name
  only their file's: `emit::encode`, `emit::encode_find` and `btemit::emit` ensure
  `op::regs::file_code`, from the operand tables (`op::regs::lemma_placed_file`).

  The flags are related only while live (`op::regs::agree_l`): `lemma_nstep_agree_l` shows that
  from states agreeing on the file, and on the flags if live (as a `Br` needs), an operation
  leaves them agreeing on the flags when they were live or it wrote them, which covers every
  operation `op::nlive_after` says the flags are live after. The vector registers are related
  through a vector map (`op::regs::vmap_ok`, `op::regs::vregs_rel`) over the twelve the
  profiles name (`op::regs::vfile`: v0, v1, v4, v5, v16-v23, which fit x86-64's xmm0-xmm15
  under a map but not under the identity). The elements and the values moved out of them read and
  write only the vector registers an operation names (`op::regs::vnames`; `lemma_nvregs_names`,
  `lemma_nvregs_b_names`), the emitters' operations name only `vfile`'s
  (`op::regs::lemma_placed_vfile`, from the operand tables), and the profiles' meanings read only
  those: `lemma_nstep_c_agree_l` and `lemma_nstep_b_agree_l` relate states that agree on the
  file, on the flags while live and on a set of vector registers holding those the operation
  names. Through a map, `lemma_nstep_c_vmap` and `lemma_nstep_b_vmap`: a machine whose vector
  registers hold the neutral ones steps as the neutral meaning does on the registers read back
  through the map (`op::regs::vpull`), and writing the operation's vector registers through the
  map (`op::regs::vpush`) keeps the relation. Memory stays identical. aarch64's maps are the
  identity with no spill slot (`op::regs::lemma_a64_map`, `op::regs::lemma_a64_vmap`), and
  `op::regs::lemma_a64_step_map` and `lemma_a64_steps_map` prove its lowering through the
  register map. The equalities the transport uses are the identity's instances of the general
  lemmas: `lemma_nstep_agree`, `lemma_nstep_c_agree`, `lemma_nstep_b_agree` (flags live, every
  vector register in the set). Besides them, only x86-64's lowering consumes
  `op::regs::regs_rel` (`op::x64::x64_regs`), `op::regs::vregs_rel` (`op::x64::xvec_rel`) and
  `op::regs::spills` (`op::x64::lemma_x64_map`).
- **What a second architecture adds.** Its machine model (its own S-jit-2 row, section 4) and
  its lowering of each operation, refined against each operation's meaning through:
  - a general-register map for each file (`op::regs::map_ok`, spilling only cold registers),
    the registers related through it (`op::regs::regs_rel`);
  - a vector-register map (`op::regs::vmap_ok` over `op::regs::vfile`, which for x86-64 places
    the twelve named registers in xmm0-xmm15), its lowering's vector registers after each
    operation the `op::regs::vpush` of the neutral result (`lemma_nstep_c_vmap`,
    `lemma_nstep_b_vmap`);
  - the flags, equal only while live (`op::regs::agree_l`, `lemma_nstep_agree_l`; along a run,
    `op::lemma_flags_live`);
  - the memory, with its spill area: JS1 as stated bounds aarch64's accesses only, so a spilling
    architecture states that its spill slots (`op::regs::spills`) are its own and that JS1's
    other accesses keep away from them;
  - a branch's target placed through its own length table.

  The general agree lemmas (`lemma_nstep_agree_l`, `lemma_nstep_c_agree_l`,
  `lemma_nstep_b_agree_l`, and the vector map's `lemma_nstep_c_vmap`, `lemma_nstep_b_vmap`)
  relate the general file, the vector registers and the flags as above, and fix only the memory
  as identical; the run lemmas (`op::lemma_a64_run`, `lemma_a64_exec_c`, `lemma_a64_exec_b`) are
  still stated as aarch64's equalities and are restated over these relations. JS1, JS2, JS3, JF1
  and JS3' then follow over the same operations, as they do for aarch64. JS7 is stated over
  aarch64's words (`templates::lowered`, `btlowered`); a second
  architecture restates it over its bytes, as x86-64 does for the linear profile
  (`templates::xlowered`, `lemma_x64_js7`). Its proofs read aarch64's definitions (`check::step`,
  `sim::step_c`, `btsim::step_b`) only as the functions the transport goes through, never the
  claim that aarch64 hardware runs them.
- **x86-64, linear programs, end to end** (`op::x64::lemma_x64_native`, `lemma_x64_native_find`;
  JIT1 statement 21; run with the `x86-jit` feature, the C API's default, and in tests). For the
  operations of every program `emit::encode` or
  `emit::find::encode_find` returns (each code premise is one of their ensures), placed as
  x86-64 bytes and called at `op::x64::xentry` (a plain System V call of `Entry`,
  `op::x64::xcall`: the six register arguments in rdi, rsi, rdx, rcx, r8 and r9, `found` and
  `word` in the words at rsp + 8 and rsp + 16, which the prologue loads into rax and r10,
  rsp + 8 a multiple of 16; the slot arrays at rcx and r8, `xsep`), on memory meeting
  S-jit-5 and the neutral entry JS3 and JF1 ask, the run reaches a `ret` with System V's
  callee-saved state restored, only slot words and the six frame words written, and rax and the
  output slots' words holding `ir_search`'s answer (or `find_answer`'s leftmost match). It is
  `op::lin::lemma_native` (`lemma_native_find`) composed with `lemma_x64_abi_c` at the return
  they find. The bytes are produced by verified code: `emit::encode_x64`
  (`emit::find::encode_find_x64`) ensures what `emit::encode` (`encode_find`) does and that its
  bytes are `op::x64::xbytes` of those operations, by
  `op::x64::xemit::emit_x64` (the operations read back from the slots, each placed at its
  `xpos`, each branch's target found by the word it names, each lowering encoded into one buffer
  reserved for all the bytes, so it fails only for want of memory). On x86-64 with the
  `x86-jit` feature (cg-pcre2's and the C API's; the C API's default turns both on) `native::encode` and
  `encode_find` carry the bytes (`Encoded::x64_bytes`, invariant `validate::x64_program_code`:
  the theorem's code premises), and the C API maps them W^X as it maps aarch64's
  (`exec::pages_new` with `x64`, `pages_exec`) and calls them as the plain System V call `xentry` is
  (`exec::pages_call` with its x86-64 premise, S-jit-3-x64). No token, so no x86-64 code, exists without BMI1. The
  slot arrays are `out` and the call's own `path`, apart from each other, the subject and the
  tables, and the frame below the caller's rsp holds nothing live (`xsep`). The 16-byte loads
  stay inside the subject and `CODE_DATA`: the bytes' invariant carries the aarch64
  certificate of the same operations (`validate::a64_certified`, in `x64_ops`, so `Code`'s
  x86-64 invariant and `pages_call`'s premise state it), which bounds those loads, and the
  register map gives the same addresses (`op::x64::lemma_x64_vload_addr`), so nothing is
  padded. The aarch64 bound carries over to the x86-64 run, proved: at every operation the
  certified neutral run with memory reaches (`op::lin::lemma_cert_safe_c`, JS1 over
  `nexec_c`), the x86-64 state at its first byte holds its registers, so each load's
  address, a unit, a class or word-table byte, the 16 units of a `movdqu` at x0 + x2, a
  word-table row, is inside its buffer (`op::x64::xload::lemma_x64_loads_c`), and
  `lemma_x64_native` and `lemma_x64_native_find` state it of their run
  (`xload::xload_at` at every count of operations, from the certificate, its entry and
  `xload::xspace`); S-jit-3-x64 keeps only that the call's arguments are the certificate's
  entry and the buffers lie in the address space.
  JS7 holds over the bytes before they are mapped: `encode_x64` and `encode_find_x64` ensure
  `templates::xlowered` (every compare immediate a class index of the program or its newline,
  a `mov` immediate 0, 1 or a tries count, every slot displacement below the width and a path
  slot saved, every word-table displacement `16(16 + u)`, every other immediate a constant of
  the lowering; `templates::lemma_x64_js7` states it of every instruction the placed bytes
  hold), and `x64_ops` carries it into the invariant.
  `exec::x64_tests` runs every corpus program's x86-64 code, anchored and find, against
  `interpret`.
- **x86-64, backtracking programs, end to end** (`op::x64::xbtn::lemma_x64_bt_native`,
  `lemma_x64_bt_kept`; JIT1 statement 21; run with the `x86-jit` feature, the C API's default, and
  in
  tests). For the operations `btemit::emit` builds (`op::x64::xbtn::x64_bt_ops`: each a kind
  and operands x86-64 lowers, `xbt::x64_code_bt` from `xkinds_bt` and the profile
  `op::bt::nbt_code`, which `emit` now ensures; the flags rule; the landing pad first), placed
  as x86-64 bytes and called as System V calls `BtEntry` (`xbtm::xentry_b`: the window,
  length, position, block and class map in rdi, rsi, rdx, rcx and r9, the region's base in r8,
  `top` and `limit` in the two stack words, the vector registers in the xmm registers through
  the vector map, the block, region and frame apart, `xbt_sep`), a run whose x86-64 state at
  the neutral run's return reaches the `ret` with status 0, 1 or 3 in rax and a block
  (`xbtn::xbt_run_from`, `xret_b`) answers the search as the state model's attempts
  (`btcall::bt_searched`) and keeps every block word outside the store range (`bt_kept`):
  `xbtm::lemma_x64_abi_bm` gives rax = the neutral status and the block words = the neutral
  block, so the neutral run is one `op::bt::nbt_run_from` names, and `op::bt::lemma_bt_native_of`
  and `lemma_bt_kept_of` (one run of the emitter's operations, section 3.9) finish. Every access
  the run makes lands at the certificate's bound (`xbtn::xat_ok`: units inside the window, the
  class map's entries and the vector skip's constants inside its first 320 bytes, a caseless
  backreference's fold loads at 320..576 (BT-ref-i), block words below
  the block's words, stores in the store range, frame words inside the region). Status 2
  promises nothing, as on aarch64. JS7 holds over the bytes: `templates::xlowered_bt` (a
  compare immediate a class index, a site id or a constant (`templates::cmp_const`: 0x80, and
  `K`, `k`, `S`, `s` for BT-ref-iU's bail check, and from BT-R (JIT1-bt-nl) LF, VT, FF,
  CR and NEL, and from BT-wide (JIT-UTF-wide) a wide member's unit, 0x80 to 0xFF,
  `templates::wide_unit`, and from BT-ref-tk (JIT-UTF-reftk) `I` and `i`) in ebx, a
  `mov` immediate a status at most
  3 in edi or a site id in r13d, block displacements below the block's words, stores in the
  store range, frame displacements below a frame's words, the spill and stack-argument words,
  the add and subtract immediates under 0x1000 and a frame's bytes for x16, the constants'
  `movdqu`s inside the class map's 320 bytes; `templates::lemma_x64_js7_bt` of every instruction
  the placed bytes hold), from the aarch64 placement's `btlowered::lowered` and certificate. The
  bytes are produced by verified code: `btemit::encode_x64` (`emit`, then
  `op::x64::xemit::emit_x64_bt`, the linear placement with the backtracking lowerings) ensures
  `xbtn::x64_bt_program_code` of them (the theorem's code premises with JS7), which
  `btcall::BtEncoded` carries (`x64_bytes`) when `BtPlan::emit` runs on x86-64 with the feature;
  the C API maps them (`exec::new_bt_map` with `x64`, `pages_new` with BMI1) and calls them with
  their premise (`exec::callable_bt`, `pages_call_bt` with `x64`, whose return is the model's
  run, `xbtn::xbt_ran`, S-jit-3-x64), and `BtMap::run` proves its answer by
  `xbtn::lemma_bt_native_x64` and `lemma_bt_kept_x64`. The x86-64 bytes run in S-jit-2-x64's
  computed model against the VM on any host (`bttests::the_bt_x64_code_answers_as_the_vm`,
  `the_bt_x64_search_answers_as_the_vm`) and on hardware in CI's test/amd64 leg, whose default
  build has the feature (`exec::bt_tests`, `jit::bt_calls_answer_as_no_jit`).
- **The bytes stay the same.** `golden::the_emitted_code_is_the_golden_code` holds the code the
  emitters make for the corpus and the bench patterns (anchored, find, dense, backtracking, and
  the find code the mapper gets, `find_code`'s, over the program or its `scan_ordered`
  renaming) to the digests in `native/golden.txt`, and round-trips every word through the
  neutral layer.
  `CG_PCRE2_JIT_BYTES=FILE` writes the per-program listing for a word-for-word diff of two trees.
  `golden.txt` has one line per program and kind: the kind, the program (its corpus
  `testinputN:LINE`, or its pattern), and the FNV-1a digest of its code; a dense program's line
  covers its twelve start kinds. A change that moves only its own programs' words changes only
  their lines, so two families in flight do not conflict there. After an intended change the
  failure prints the lines to add and drop, and `CG_PCRE2_GOLDEN=FILE` writes the whole file.
  The file carries no history: a PR body gives its `CG_PCRE2_JIT_BYTES` diff (how many programs
  gained or changed code), and git log keeps it.

## 3. The backtracking profile

### 3.1 Granularity: an attempt, then a search

The native code is an **attempt** (BT1c): in front of the VM in `exec::exec_inner`, past
`prepare` and the attempt's own match call. That is where the budget is per attempt, and where
`exec_attempt`'s postconditions (`vm_run_c` equality, `slots_within`, `wt_outcome`) are stated.

- **An answer.** Its slots are copied into the VM's state, which is verified Rust.
- **A bail.** It falls through to the VM's attempt unchanged: the native code writes only its own
  buffers.

The same code then serves two wider entries:
- **BT-F:** the bumpalong over a range of starts in one native call (`vm::bt::native_search`,
  statement 19). It answers the leftmost start whose attempt matches, as JF1's
  `lemma_find_leftmost` does for one-pass tables.
- **BT-E:** the lean entry. A `pcre2_jit_match` call that one native search answers skips the
  VM driver (`vm::bt::lean_run`).

### 3.2 The ABI (`BtEntry`)

```
extern "C" fn(subject: *const u8, len: usize, at: usize, block: *mut u64, frames: *mut u64,
              classes: *const u8, top: *mut u64 /* = frames */, limit: *const u64) -> usize
```

| register | holds | written by the code |
|---|---|---|
| x0 | the window; on return, the status | only at an exit |
| x1 | the current subject end: the window's length at the entry (BT-send) | only `mov x1, x11`, under a fact that x11 is at most the window's length; no shipped program yet |
| x2 | the position | yes |
| x3 | the **block** | stores only into its variable and result words |
| x4 | the frame region's base | never |
| x5 | the class map, 576 bytes: unit to class in the first 256, the vector skip's constants in the 64 after them, and the fold table (the tables' lower-case map, BT-ref-i) in the 256 at `btcheck::FOLD` = 320 | never |
| x6 | the frame top, `x4 <= x6 <= x7` | yes |
| x7 | the frame region's limit | never |
| w8 | the match calls left | yes |
| w9 | the unit, then its class | yes |
| x10, x11 | scratch (a backreference's units, a lookbehind's floor); x11 a site id before a push | yes |
| x12 | the window's length, copied for a layout with `btcheck::Shape::x12` (BT-send) | only `mov x12, x1`, while x1 is the window's length; no shipped program yet |
| x13 | the heap bytes left | yes |
| x14 | a frame's aux word | yes |
| x15 | a repeat's count, the unit an anchor or `\b` reads before the position, or a lookaround's cursor | yes |
| x16 | the frame being pushed or popped; from BT-link also a call's frame end loaded from a block word (`ldr x16, [x3, #8k]`), stored back (`str x16, [x3, #8k]`), tested word-aligned (`and x9, x16, #7; cbnz x9`) and moved to the frame's start (`sub x16, x16, #FS`) | yes; the link forms in a called group's end since BT-link S3 |
| x17 | a repeat's start | yes |

x18 to x30 and sp are never written.

**Statuses:**
- **0:** no attempt from `at` to the last start matched; or, with `B_AT` at or above 2^63, a
  verb ended the attempt (BT-verbs): `B_AT` holds its code, 2^63 plus 1 for `(*COMMIT)`, 2 or 4 for
  `(*PRUNE)` and `(*THEN)`, 3 for `(*SKIP)`, whose position is in `B_END` (`btnative::vanswer`).
  No other status and no other result word: `B_AT` is in JS1's store range.
- **1:** a match, its start in `B_AT` and its end in `B_END`.
- **2:** a bail. It answers nothing.
- **3:** the bail class's exit: every attempt before `B_AT` failed, and the one at `B_AT` was not
  decided.

**The block** (`btenc::B_CALLS` ...) is one `Vec<u64>` that the C API owns and Rust fills:
- **the call's words:** the credit, the heap room, the start offset, the flags, `\b`'s floor,
  the last start, and the unset and zero words the next start resets from;
- **the result words** `B_END` and `B_AT`;
- **the variables:** the capture slots, the registers and the match start, and in a layout with
  the mark's words (BT-mark, a program with a mark-setting verb) the mark after the match start
  (`btsim::vmark`);
- **`B_LAST`** in such a layout, past the variables (`btsim::blast`): the call's last mark, an
  input word as well as a result. `vm::bt::attempt_mark` writes it before each attempt from
  `MatchState::nomatch_mark` (`LeanBuf::set_last`, `btcall::bt_block0`'s `ll.mark` clause: unset
  or a mark's index), the mark-setting verbs store into it, and after status 0 or 1 it is the
  call's new last mark (`btcall::bt_marks`, `mark_words`; a word that is no mark's bails). A
  snapshot restores the mark variable but not `B_LAST`, so a no match, `(*COMMIT)`, `(*PRUNE)` or
  `(*SKIP)` reports the last mark set in any attempt of the call, as the VM does;
- **the program's data:** each repeat's counts and each `RegSet`'s value (and a mark layout's
  verb names' indices first, at `btsim::d0`).

The match data keeps two blocks between calls, the lean entry's and the driver's (its native
attempts' and searches'), each a `vm::bt::LeanBuf` tagged with the id of the code it was filled
for. A call or attempt on that code writes only the call's words and the variables
(`refill_block`); the program's data and the unset and zero words stay (`lean_kept`, the type
invariant, from `btcall::bt_kept` after a call that answered; a bail clears the tag, and the next
fill writes the block in place, `kept_words`, resizing only a block of another length). Before the
driver kept the block across a call's attempts, it was filled whole at every attempt, a few ns of
each short attempt.

No count or value of the pattern is an immediate (JS7), but a lookbehind's length: the `SubImm`
of `sub x15, x2, #len`, below 0x1000, which JS7's `from_program_bt` leaves free; and a wide
caseless item's member units (BT-wide, `btwide::chk_insns`): each unit of each member's
UTF-8 encoding is the immediate of a `cmp w9` of its own (`templates::wide_unit`), one byte from
0x80 to 0xFF, never below 0x80, at most 16 an item (one to four members of two to four units),
each in a word of its own. A wide caseless backreference (BT-refu-wide, `btrefw`) adds its
table's keys' units (`kchk_insns`, a `cmp w9` each, seven or eight words apart) and its keys'
classes' encodings' units (the trie's dispatch, `dsp_insns`: a `cmp w9, #u; b.eq` pair per
candidate at a node, so two words apart), all at or above 0x80 under the same `wide_unit` bound
(`lemma_refw_lowered`), at most 64 keys a table (`btwide::REFW_KEYS`). JS7 bounds each such
immediate's value, not their spacing. On x86-64 each is the low byte of a `cmp ebx, imm32` whose
other bytes are zero.

### 3.3 Frames: snapshots, no trail

A frame is `4 + NV` words, where NV is the variable count:
- the site id (below 1024);
- the position;
- an aux word (a greedy repeat's floor, or a lazy repeat's counts left);
- the heap bytes left before the push;
- a snapshot of the variables.

**Push.** The guard `add x16, x6, #FS; cmp x16, x7; b.hi BAIL` keeps the frame inside the
region: a full region bails. The frame's stores follow, then `mov x6, x16`.

**Pop.** The guard `sub x16, x6, #FS; cmp x16, x4; b.lo` goes to no match, or to the next
start. The frame's loads follow, then `cmp x2, x1; b.hi BAIL` after the loaded position. The
snapshot is copied back, and the code dispatches on the site.

**Why snapshots.**
- `vm_run_c`'s choice points snapshot the whole configuration, so the proof needs no undo
  specification.
- Every store address is a base register plus a bounded immediate.
- The VM's trail is still mirrored in the heap figure. Each variable write while a frame is open
  charges the trail's bytes, and a pop restores the push's figure.
- Layer 1 refuses programs with more than 495 variables (`btenc::MAX_VARS`) or 246 groups
  (`MAX_CAPS`); it was 16 and 7 before BT-vars. 495 is where a frame's bytes stay a
  12-bit immediate and the checker's frame, and a called group's end with 63 returns, each
  restoring every variable, stays a template within 0x10000 words
  (JIT1-bt-vars).

### 3.4 Backtracking dispatch

- Each push site gets an id below 1024; a program with more is refused (`MAX_SITES`).
- The backtrack routine loads the site into w9 and runs a compare tree to the site's resume
  template. An id outside the table bails.
- Up to `btsim::DISP_CHAIN_MAX` (4) sites, the tree is a chain (`btsim::disp_chain`): `cmp w9,
  #s; b.eq` to each site's template in id order, `2n` words, a miss falling through to the
  `b BAIL`. The chain and the search below run as many words on average at 3 and 4 sites, and
  the search fewer from 5; the chain is cheaper for one or two sites, where a pattern like
  `(ab|cd|ef)\1` backtracks most, and a 4-site alternation such as `(ab|cd|ef|gh|ij)\1` measured
  faster on it.
- Above that, the tree is a binary search over the ids (`btsim::disp_tree`). Over the ids `lo..hi`,
  with `mid = (lo + hi) / 2`, it is `cmp w9, #mid; b.eq` to `mid`'s template, then `b.lo` to the
  tree over `lo..mid`, which lies after the tree over `mid + 1..hi`. An empty range is a `b` to
  the `b BAIL` after the tree. The tree is `4n + 1` words for `n` sites, and a backtrack meets at
  most `ceil(log2(n + 1))` compares (10 for 1023 sites), where the linear chain it replaced met
  up to `n`.
- So there is no indirect branch, no return-address stack and no computed target. The checker's
  rule holds unchanged: every branch lands in the code.

### 3.5 Templates

Each VM instruction has a head word. A template that fails branches to the backtrack routine.

- **Unit tests** (`Char`, `Class`, `Any`, ... and `Literal` unrolled):
  - `cmp x2, x1; b.hs FAIL`;
  - `ldrb w9, [x0, x2]` and the class load;
  - the class compare;
  - `add x2, x2, #1`.

  The class map partitions the units by every item's membership, so a unit of the pattern reaches
  code only as a class index (JS7), but a wide caseless item's member units (BT-wide; 3.2, its last
  paragraph).
- **`RepeatOne`** over a local item: a run under the bound check. The resume templates give one
  back (greedy) or take one more (lazy), as the spec's `rep_back` does.
- **`Split`:** push a frame with the second branch's site, then go to the first.
- **`Jump`:** a branch. A backward one is charged.
- **`Assert` and `WordBoundary`** (BT-WB, statement 18): the anchors for single-unit newlines,
  and non-UCP `\b`, from the classes of the units at and before the position (the word units
  are a class set from the pattern's own tables). UCP is refused.
- **`Backref`** (BT3, statement 17): case-sensitive. A span longer than the rest of the window
  backtracks before the loop, as upstream's `match_ref` checks the length first (`add x11, x14,
  x2; add x10, x1, x15; cmp x11, x10; b.hi BACK`, `btsim::ref_fit_insns`). Then a unit
  loop whose both ends are checked against the length. A caseless one outside UTF and UCP mode (BT-ref-i, VS-ref-i's
  `spec::refi_end_c`) runs the same loop with each of the two units read through the fold
  table before the compare (`ldrb w10, [x0, x2]; ldrb w11, [x0, x15]; add x10, x10, #320;
  ldrb w10, [x5, x10]; add x11, x11, #320; ldrb w11, [x5, x11]; cmp w10, w11; b.ne BACK`,
  `btsim::refi_loop_insns`). The table is the program's tables' `lcc` map, as the VM's
  `unicode::caseless_backref` compares, and it is data past the class map, not code (JS7). The
  checker's operand table admits the two loads (`ldrb w10|w11, [x5, x10|x11]`, operands
  `check::wf` already had) and `add x10, x10, #imm`; its facts `u10`/`u11` (a unit) and
  `k10`/`k11` (`320 <= xT < 576`) bound them (JS1). Such a program takes the driver's
  attempts only (`Bt::looks`, `has_look`), as a lookaround's does. A caseless `BackrefList`
  outside UTF and UCP mode is BT-reflist-i's, and a case-sensitive one BT-reflist's
  (below); a caseless one in UTF or UCP mode stays refused. A caseless `Backref` under UCP
  outside UTF mode (BT-ref-iu, JIT-UTF-foldu) runs the same loop with
  a different table: Unicode caseless equality restricted to units below 256 has classes of one
  or two units, so the layout's table is one entry per class (`btfoldu::foldu_of`), proved to
  decide `spec::caseless_eq_spec` for every pair (`btfoldu::lemma_foldu_part`, over the
  unicode crate's tables evaluated below 256), without Turkish casing or `CASELESS_RESTRICT`; `btfoldu::lemma_walk_fold` makes
  `spec::refu_walk` outside UTF mode the loop's compare. In a UTF program outside UCP mode (BT-ref-iU,
  VS-ref-iU's `spec::refu_end_c`), without Turkish casing or `CASELESS_RESTRICT` and with the
  tables' lower case ASCII's below 0x80 (`btutf::refu_ascii`), the same loop checks each pair
  in w9 first (`btsim::refi_bail_insns`): `ldrb w9, [x0, x15]; cmp w9, #0x80; b.hs
  B3` bails at a group's unit at or above 0x80; `ldrb w9, [x0, x2]; cmp w9, #0x80; b.lo` goes
  on to the compare at a subject's unit below it; else the group's unit is read again and
  `cmp w9, #K|#k|#S|#s; b.eq B3` bails at the four ASCII letters whose caseless sets hold a
  character at or above U+0080 (U+212A, U+017F), and any other falls into the compare, where
  the fold table keeps the units below 0x80 and those at or above it apart (`btsim::fold_apart`,
  checked where the layout is admitted), so the pair is a mismatch and the loop backtracks
  natively. Below 0x80 the Unicode compare is the tables' one, and an ASCII character outside
  `K`, `k`, `S` and `s` matches no character at or above U+0080 (`btutf::lemma_refu_ascii`), so
  the read-set bridge carries the answer (`btutf::ref_reads`). UCP mode and Turkish casing stay
  refused in UTF mode. A case-sensitive duplicate-name reference (`BackrefList`, BT-reflist,
  upstream's `OP_DNREF`) of one to 8 groups, each the program's (`btsim::reflist_ok`), compares
  the first of its groups whose slots are both set, else its last (`spec::ref_first_c`): each
  group but the last gets BT-cond's group test (`btsim::rsel_insns` of `cgrp_insns`: `ldr x15`,
  `add x11, x15, #1; cbz x11` to the next test, `ldr x14`, `add x11, x14, #1; cbnz x11` on),
  whose set exit goes into the last group's backreference template two words in, past its two
  loads, with that group's span in x15 and x14; past the last test the last group's template
  runs from its start (`btsim::reflist_insns`, `btref::lemma_reflist`). No new form, operand or
  fact. In UTF mode the bail class's check is the case-sensitive one's.
- **One-step lookarounds** (BT2a, `spec::look1_at`): a `LookStart` that is atomic or negative,
  ahead or behind by one length, its body one local item. The cursor x15 is
  put at the position (`add x15, x2, #0`) or the length before it (`ldr x11, [x3, #B_FLOOR];
  sub x15, x2, #len; cmp x11, x15; b.hi NO`). The body's unit tests read at x15 with the unit
  test's forms (`cmp x15, x1; b.hs NO; ldrb w9, [x0, x15]`, the class compare, `add x15, x15,
  #1`), then `b YES`. YES is the head past the `LookEnd` for a positive lookaround, NO the
  backtrack routine; a negative one swaps them. x2 never moves and no frame is pushed. A
  lookbehind whose position is shorter than its length wraps x15 past the window, which the
  body's first unit test turns away. The `LookEnd`'s template is the bail exit: only a branch
  into the body reaches it, and there `vm_run_c` has no answer. There is no heap charge:
  `rel_core` has none, and the step's room is the credit's (VS-look's `charged_np`).
  In UTF mode (VS-look-U) the program has the bail class: the body's unit tests bail at
  a unit of it, and a lookbehind first tests the unit before the position against every class
  but the bail class (`sub x15, x2, #1`, a unit test, `sub x15, x2, #len`), since a unit there at
  or above 0x80 can make the VM's walk back of `len` characters land elsewhere ("ab\x80c":
  `(?<=ab)` holds at the `c`). A lookbehind's body is not `.` (a lookahead's may be,
  BT-look1-dot), and is an ASCII literal of its length or, for a length of 1, any other item
  (`btutf::look1_utf_at`); others stay on the VM.
- **Groups** (BT-group, VS-group's `spec::group_step`): atomic groups, and the
  lookarounds `spec::look_g_at` takes (atomic or negative, not a condition, ahead, or behind by
  one length outside UTF mode, with a body longer than one item). A group's start pushes a
  mark: a frame whose site is the group's own. The layout gives the marks the last sites, the
  atomic groups' from `m0`, the lookarounds' from `l0` (`btsim::marks_ok`, proved of
  `btvalidate::mark_sites`' two passes, not checked at layout), so a site's kind
  is a compare.
  - `AtomicStart` and a lookahead's `LookStart` push the mark and go on into the body. A
    lookbehind's `LookStart` first finds where its body starts (`ldr x11, [x3, #B_FLOOR]; sub
    x15, x2, #len; cmp x11, x15; b.hi NO; cmp x15, x1; b.hi NO`), pushes the mark at the
    position it started from, then moves the position there through the result word `B_END`,
    which only a match writes (`add x11, x15, #0; str x11, [x3, #B_END]; ldr x2, [x3, #B_END];
    cmp x2, x1; b.hi BAIL`). NO is the backtrack routine for a positive lookbehind and the head
    past its `LookEnd` for a negative one.
  - `AtomicEnd` and `LookEnd` scan for the topmost mark: each step pops a frame (`sub x16, x6,
    #FS; cmp x16, x4; b.lo BAIL; mov x6, x16`), reads only its site (`ldr x9, [x16]; cmp w9,
    #m0` or `#l0; b.lo` the next step), and leaves the variables as they are, as the VM's cut
    does. An empty region bails (the spec is stuck there). `AtomicEnd` then bails unless the
    mark is an atomic group's (`cmp w9, #(l0 - 1); b.hi BAIL`), `LookEnd` unless it is its own
    `LookStart`'s (`cmp w9, #site; b.ne BAIL`). A positive lookaround goes on past its
    `LookEnd` at the mark's position (`ldr x2, [x16, #8]; cmp x2, x1; b.hi BAIL`); a negative
    one backtracks. A lookbehind's body is not checked to end where the lookaround started, as
    upstream's `OP_REVERSE` does not check it.
  - A mark's resume template, reached when backtracking pops it: an atomic group's or a
    positive lookaround's backtracks again (`subs w8, w8, #1; b.lo BAIL; b BACK`); a negative
    lookaround's body failed, so it goes on past the `LookEnd` at the mark's position, which
    the pop restored.

  The scan's back edge needs no charge of its own: each round pops a frame, which pays for it
  as a pop does (the certificate's `paid`). Every form is one `check::wf_bt` already had: no
  checker form or encoding changed. A group's mark counts against `MAX_SITES` with the other
  sites. Groups are `Bt::looks`, so their programs take the driver's attempts, not the native
  search (SO1 is not widened).
- **Assertion conditions** (BT-look-cond, VS-look-cond's `spec::cond_step`):
  `(?(?=..)`, `(?(?!..)`, and outside UTF mode `(?(?<=..)`, `(?(?<!..)` of one length
  (`spec::look_c_at`), in a program with no verb and no recursion. A lookbehind condition whose
  alternatives differ in length, such as `(?(?<=aa.b|ab)b).b`, is no lookbehind-kind condition:
  the compiler makes it a lookahead-kind one (`LookKind::Ahead`, `cond_no` set, negated as the
  condition is) whose body is a `Split` over one positive fixed-length lookbehind group per
  alternative (`LookKind::Behind`, no `cond_no`), so in UTF mode it takes code since
  BT-look-cond-u S2a, its groups S1's. A condition's `LookStart` gets
  a mark site from `l0` and its `LookEnd` the lookaround's scan, as a group lookaround's; only
  where they go differs:
  - The `LookStart` pushes the mark as a lookaround's does. A lookbehind too near the floor goes
    where a failed body goes (`btsim::gno`): past the `LookEnd` for a negative condition, to the
    "no" branch's head for a positive one.
  - The `LookEnd`, past the scan and its site check, puts back the match start the mark's frame
    snapshotted (`ldr x11, [x16, #8*(4+NV-1)]; str x11, [x3, #8*start]`), loads and bounds the
    mark's position as a positive lookaround's, and goes where a matched body goes
    (`btsim::ctgt`): past the `LookEnd` for a positive condition, to the "no" branch's head for a
    negative one (`btsim::cend_insns`). The captures the body set stay, as the VM's
    `assert::put_back` keeps them. The start's store charges no trail bytes: the heap figure is
    a mirror the proofs do not rely on (the credit's `exec_room` bounds the VM's limits, 3.6).
  - The mark's resume: a negative condition's body failed, so it goes on past the `LookEnd`, as a
    negative lookaround's; a positive one's goes on at its "no" branch's head, from the snapshot
    the pop restored, with no charge (`spec::vm_back_cv`'s `mark_cond` arm).

  The "no" branch's head charges (`goes_to`). Such a program is laid out as one with verbs
  (`BtLayout::verbs`, a context map whose moves follow the body, past the `LookEnd` and the "no"
  branch in the condition's context: `spec::ctx_moves`' new arm), so its answers are over
  `vm_run_cv` through `spec::lemma_run_cs_nv` (`btsim::lc_alone` in `group_ok`, until BT-look-cond-v: no verb). Every
  form is one `check::wf_bt` already had. Since BT-look-cond-v a condition
  opens a context for its assertion, as a lookaround run as a group does (its `LookEnd` in it,
  past it and the "no" branch outside), and `lc_alone` asked only that no verb be inside a
  condition's assertion (`spec::lc_verbs_out`; the second slice removes both), so verbs beside a condition run on the static
  boundaries (`spec::lemma_run_cs_start`) with no template changed. Its second slice drops that
  too: a condition of either sign stops a cutting verb inside its assertion (`spec::look_stops_c`,
  as `verbs::look_stops` does), so the verb's resume template scans to the condition's mark,
  puts it back on top and backtracks onto it: a positive condition's assertion fails, a negative
  one's holds, as upstream confines a verb to the assertion it is in.
- **`(*ACCEPT)`** (BT-accept, VS-accept's `spec::accept_end` and
  `accept_step`): an unnamed one outside UTF mode, in a program with no recursion's
  instruction (`btsim::acc_norec`), beside verbs or not (BT-accept-b), and since
  BT-accept-rec one outside every lookaround beside recursion (below). It pushes no
  frame. Its data word names the innermost
  `LookStart` whose body holds it, or itself with none (`btvalidate::encl_x`):
  - With none, the match test (`btsim::acc_top_insns`, the match template's but for one
    branch): an empty match `NOTEMPTY` or `NOTEMPTY_ATSTART` bars backtracks, a match short of
    the window's end under `ENDANCHORED` ends the attempt with no match (as the state model
    does): the drain (`btsim::drain_insns`, BT-accept-end) pops every frame, its back
    edge paid by the pop, then the backtrack routine finds none and takes the next start. Any
    other is the match, status 1.
  - Inside a lookaround, its `LookEnd`'s scan for the topmost lookaround's mark and the site
    check against that lookaround's site, the stack cut below the mark; then a negative
    lookaround backtracks and any other puts back the match start the mark snapshotted and goes
    on at the mark's position where a matched body goes (`btsim::cend_insns` to `btsim::ctgt`:
    past the `LookEnd`, or a negative condition's "no" branch), as `spec::accept_look` says.
  - Outside every lookaround in a program with recursion (BT-accept-rec,
    `btsim::acc_rec_insns`): `spec::accept_to` is then the open call's mark
    (`btaccept::lemma_accept_to_rec`), which a called group's end's scan round finds from level
    0 (`btrecurse::scan_round`, as a verb's resume does, BT-recurse-v). At it, the call's frame
    put back on top (`btsim::repush_insns`), the stack cut just above it, and on at the called
    group's `GroupEnd`, which returns from the call; every call's `spec::accept_ret` must be the
    same `GroupEnd` (`btsim::acc_tgt`, `acc_rets`, checked by `btvalidate::acc_rec_ok_x`), whose
    head charges (`btenc::charges` makes every `GroupEnd` a head in a program with an
    `(*ACCEPT)` and recursion). With none, every popped frame put back (`btrecurse::repush_loop`,
    as a called group's end's no-return path does) and the match test above. 60 words; no new
    form, operand or fact.

  Such a program is laid out as one with verbs, its answers over `vm_run_cv` through
  `spec::lemma_run_cs_nv` (no verb), which `vm_run_cs`'s new `(*ACCEPT)` arm keeps true, or
  beside a verb through `spec::lemma_run_cs_start`, whose `(*ACCEPT)` arm
  (`spec::lemma_run_cs_accept`) cuts the stack to below the topmost lookaround's mark, where
  control stood at the mark's `LookStart`. A verb's frame is one the scan passes over. Every
  form is one `check::wf_bt` already had.
- **Verbs** (BT-verbs, VS-verbs-b's `spec::vm_run_cs`): `(*COMMIT)`, `(*PRUNE)`, `(*SKIP)`,
  `(*THEN)` and the `ThenBranch` and `ThenGroupEnd` markers, outside UTF mode, with a context map
  whose builder proves it right (`btscope::ctx_map`, `spec::ctx_ok`), built once per program
  (`vm::bt::bt_covered`) and handed to the layout; the checker `btscope::ctx_check` runs only in
  tests, as an oracle. A verb pushes a frame on its own site, an
  ordinary one (below `m0`, so the groups' scans pass over it). Its resume template is a charged
  step: a marker backtracks on; a cutting verb with a scope (`btscope::vscope`: the innermost negative
  lookaround run as a group, or for `(*THEN)` the innermost open context that is not an atomic group)
  scans down to the topmost frame of the scope's site, each round a pop that reads only the site
  (`cmp w9, #S; b.ne` the next round), puts it back on top (`add x16, x6, #FS; cmp x16, x7; b.hi
  BAIL; mov x6, x16`, no store) and backtracks onto it; one with no scope stores its code (a data
  word) into `B_AT`, a `(*SKIP)` first its frame's position into `B_END`, and returns status 0.
  In a program with recursion (BT-recurse-v) a `(*COMMIT)`, `(*PRUNE)` or `(*SKIP)` with
  no scope stops instead at the open call (`spec::verb_boundary` is `spec::rec_open` there): its
  resume template (`btsim::vrec_insns`) runs a `GroupEnd`'s scan round from level 0 and
  backtracks onto the call's mark it finds, so the call fails and the caller's alternatives
  stay open; only with no open call does it end the attempt as above. Since its second slice
  so does a `(*THEN)` beside recursion with no scope, outside every lookaround in a program with
  no `ThenBranch` marker (`spec::rv_then`): it belongs to no alternation, so no marker's choice
  point is its boundary, and with no open call it ends the attempt as `(*PRUNE)` does. The
  scan's rounds are pops, so it needs no charge of its own, and the push back takes the resume's
  charged call. Verb programs are `Bt::looks`, as groups are, so they take the driver's attempts
  and stay off both native searches (SO1 is not widened; section 3.7).
- **Conditions on the capture state** (BT-cond, VS-cond's `spec::cond_next_c`): a `Cond`
  whose condition is a group or a duplicated name's list, outside UTF mode (in UTF mode too, with
  the bail class, since BT-u-cv, section 3.12). Each group's test,
  six words: `ldr x15, [x3, #8*(V0+2g)]; add x11, x15, #1; cbz x11, NEXT; ldr x14, [x3,
  #8*(V0+2g+1)]; add x11, x14, #1; cbnz x11, YES`, an unset slot's `u64::MAX` wrapping to 0; the
  last group's end test is `cbz x11, NO`, falling through to YES, the next head
  (`btsim::cond_insns`). Up to 8 groups, each the program's (`btsim::cond_ok`). A `Cond` ends its
  block and its "no" branch's head charges. Its program is laid out as a verb program's (a
  context map that follows both branches, answers over `vm_run_cv`, `spec::plain`), is
  `Bt::looks`, and takes the driver's attempts. Every form is one `check::wf_bt` already had.
- **Recursion conditions** (BT-cond-R, VS-cond-R's `spec::cond_next_r`): `(?(R)`,
  `(?(Rn)` and `(?(R&name)` in a program with recursion (`spec::cond_r_ok`), outside UTF mode and, since BT-condR-u, in UTF mode with the bail class (the condition reads no unit; `btutf_rec::lemma_cond_next_r_mode`).
  The template (`btsim::condr_insns`, `12 + 2m` words past the head's charge for `m` call
  sites; BT-link S4, JIT-BT-link) is the call link's load
  (`btrecurse::link_insns`, as a called group's end's, below "The call link"), which goes to
  the "no" branch's head NO with no open call and otherwise leaves the innermost open call's
  site (`spec::rec_open`) in x9. A compare over the sites of the calls into the condition's
  group or list (`btsim::condr_calls`, `ctree_insns`: `cmp x9, #site; b.eq YES` per call)
  goes to YES, the next head; past it a `b` goes to YES for `(?(R)` and to NO for the others.
  The position, the state and the stack stay; only x9, x16 and the flags move. The layout
  (`btsim::condr_ok`): the link word (`l.rec`), the recursion's sites (`0 <= c0 < e0 < m0 <=
  nsites`, `m0 <= 255`), fewer than 64 calls (the bail class allowed since BT-condR-u), the "no"
  branch past the `Cond`. `btchain::rec_loop_free` reads the conditions: from a group's
  entry, before any further call, the innermost open call is that group's, so a condition
  takes only the arm it holds on there (`btchain::cond_r_arm`). Before BT-link S4 the template
  scanned the frames down to the innermost open call's mark (`btrecurse::scan_round`) and put
  every popped frame back (`btrecurse::repush_loop`), so the route refused a condition the run
  reaches again in its own call level, inside a repeat (`btchain::rec_end_once`), and
  one backtracking reaches again there, behind a choice, a repeat or a call
  (`btchain::condr_reentry_free`: `(?1)?(?:x)*(?(R)y|w)(q){0}` over N times `x` ran 9
  times main's VM at N = 1000 and 35 times at N = 4000). The load costs the same at any
  depth, so both refusals are gone. No new form, operand or fact.
- **Counted groups** (BT-count, VS-count's `spec::count_next_c`): a `Repeat` loads its
  count and its two data words, its minimum and its maximum (`u64::MAX` for none, past every
  count): `ldr x11, [x3, #8*R]; ldr x15, [x3, #8*D]; cmp x11, x15; b.lo BODY; ldr x15, [x3,
  #8*(D+1)]; cmp x11, x15; b.hs EXIT`, then its frame pushed as a `Split`'s (a `ChoiceC::At`
  resuming at the exit for a greedy one, at the body for a lazy one, `btsim::count_res`; the
  site's resume template is one `b`), on to the body (greedy, the next head) or `b EXIT` (lazy)
  (`btsim::count_insns`). A `NullCheck` is `ldr x11, [x3, #8*R]; cmp x2, x11; b.eq EXIT`. Both
  end their block, and the heads they go to charge. Their programs are laid out as verb
  programs (a context map that follows both ways, answers over `vm_run_cv`, `spec::plain`), are
  `Bt::looks`, and take the driver's attempts. Every form is one `check::wf_bt` already had.
  Outside UTF mode at first; in UTF mode too, with the bail class, since BT-u-cv (section 3.12).
- **Recursion** (BT-recurse, first slice; JIT1 statement 29):
  a `Recurse` charges `spec::call_cost`, pushes its frame on its site (the call's mark: its
  snapshot is the caller's state) and branches to the group. A `GroupEnd` pushes the return's
  mark, then scans down as `spec::rec_open` reads the stack, each round a pop that reads only the
  site (`sub x16, x6, #FS; cmp x16, x4; b.lo NONE; mov x6, x16; sub x14, x14, #1; ldr x9, [x16]`),
  the calls' sites in `c0..e0`, the returns' in `e0..m0` (`cmp w9, #c0; b.lo`, `cmp w9, #e0;
  b.lo CALL`, `cmp w9, #(m0 - 1); b.hi`), x15 the level (`add x15, x15, #1` at a return's mark;
  at a call `cbz x15, FOUND` or `sub x15, x15, #1`). FOUND is a compare tree over the calls into
  the group (`cmp w9, #s; b.eq`); each call's return restores the caller's variables from its
  frame but the return list's slots and the match start (`ldr x11, [x16, #8*(4+v)]; str x11,
  [x3, #8*(V0+v)]`), puts every popped frame back (`cmp x15, x14; b.eq`, a charged call, `add
  x16, x6, #FS; cmp x16, x7; b.hi BAIL; mov x6, x16`, no store), charges `spec::ret_cost` and
  branches past the call. With no open recursion, or one into another group, every popped frame
  but the mark goes back and the code goes on. A mark's resume template is a charged step back.
  Every form is one `check::wf_bt` already had. The run equations (`btrecrun`) are against
  `spec::vm_run_cs`'s `Recurse` and `GroupEnd` arms, which are `vm_run_cv`'s; with no verb the
  two runs are one (`spec::lemma_run_cs_nv`, which since BT-recurse-v also takes
  `spec::rv_verbs`). The programs are those whose verbs are unnamed `(*COMMIT)`, `(*PRUNE)` and
  `(*SKIP)` that no negative lookaround or assertion condition encloses, and unnamed `(*THEN)`
  that no lookaround encloses in a program with no `ThenBranch` marker (`btrecurse::rec_alone`,
  carried by `btsim::marks_ok` through `btrecurse::recs_ok`, with the sites' order; the first
  slice kept every verb out, until BT-recurse-v, and atomic groups and lookarounds, until
  BT-recurse-cut: a group's mark is a frame whose site is past the recursion's, which a
  `GroupEnd`'s scan steps over as `spec::rec_open` does, a group's scan steps over the
  recursion's frames as `spec::top_mark` does, and the group's cut is balanced under the chain
  map, `levels::lemma_lv_close`), outside UTF mode, laid out as verb programs
  (no bail class); `bt_scan` takes them under `specified_cv` with a chain map
  (`btchain::chain_build`, checked by `chain_check` against `levels::chain_ok`) and every
  return list the program's (`spec::rec_ready`). They take the driver's attempts. The VM's
  recursion loop check (`PCRE2_ERROR_RECURSELOOP`, a call into a group at the position and
  last-used unit of the innermost recursion into it) is outside the state model, so a program
  where a group can call itself back without consuming a unit (`btchain::rec_loop_free`, a
  search over the moves that may consume none) stays on the VM: elsewhere the check never fires,
  and the native code's answers are the VM's. The search follows a call back to the instruction
  after it only through a return from its group (its `GroupEnd` or an `(*ACCEPT)`), and while
  the call it began in is the innermost open one that call's group end ends the path and another
  group's end goes on inline only (BT-recurse-loop). So does one with a call inside a lookbehind's body
  whose group's call makes a further call, where the position goes back and the units consumed
  no longer keep a call off its entry position (a call there into a group whose call makes
  none is taken since BT-recurse-lb: `btchain::leaf`, `lb_leaf`). A call inside a lookaround
  can reach a `\K`: without `PCRE2_EXTRA_ALLOW_LOOKAROUND_BSK` the VM answers
  `PCRE2_ERROR_BAD_BACKSLASH_K` for a match starting past its end or before the start offset
  (`Machine::check_start`), which the state model reports as a match, so a native attempt whose
  match starts there bails and the VM answers it (`vm::bt::copy_match_cold`, BT-recurse-bsk;
  BT-recurse-cut refused those programs). Under the option the VM reports that match, and so
  does the native attempt, with no bail. A `GroupEnd` reads the innermost open call in one
  load since BT-link S3 (below, "The call link"), so it costs the same at any depth,
  and a group run inline inside a repeat or reached from a loop's exit with nothing taken is
  no longer refused (`btchain::rec_end_once` asked the first, and `end_reentry_free`,
  the second). A recursion condition reads the same load since BT-link S4, and
  `rec_end_once` and `btchain::condr_reentry_free`, which refused one the run or backtracking
  reaches again in its own call level, are gone too.
- **The call link** (BT-link S2; JIT-BT-link, S2): in a layout with
  recursion (`btsim::BtLay::rec`) block word `btsim::blink`, past the variables and the mark
  word, keeps the innermost open call's frame end (0 with none), and the data words move up by
  one (`btsim::d0`). The entry goes through the stub, which zeroes it (`ldr x11, [x3,
  #8*B_ZERO]; str x11, [x3, #8L]`, `btsim::lz_insns`); without a skip the stub branches back to
  the first template, so it charges a call first (`subs w8, w8, #1; b.lo BAIL`), which the
  checker's rule for a branch back asks. A call loads it into x14 before its
  push, so the frame's aux word keeps the caller's link, and stores the new frame's end (`str
  x16, [x3, #8L]`); a `GroupEnd` loads it before the return's mark push; a return puts the
  call frame's aux word back (`ldr x11, [x16, #16]; str x11, [x3, #8L]`), and a call's resume
  template puts back the link its pop left in x14 (`add x11, x14, #0; str x11, [x3, #8L]`). A
  group's mark (an atomic group's, a lookaround's) loads the link before its push
  (`btsim::lk_ld`), and its end reloads it from the mark after the scan (`btsim::lk_rl`). The
  invariant is `btlink::link_ok`, which `btnative::rel_core` adds in a layout with recursion.
  A layout without recursion is unchanged. A `GroupEnd` reads the word (BT-link S3;
  `btrecurse::end_insns`, `link_insns`): `ldr x16, [x3, #8L]; cmp x16, x4; b.ls NEXT; cmp
  x16, x7; b.hi BAIL; and x9, x16, #7; cbnz x9, BAIL; sub x16, x16, #FS; cmp x16, x4; b.lo
  BAIL; ldr x9, [x16, #0]` goes on past the end with no open call (a link at or below the
  frames' base) and otherwise loads the open call's site; the compare tree over the sites of
  the calls into the group (`ctree_insns`) goes on past the end when none is the call's (a
  call into another group), else to the return: the link into x14, the return's mark's push,
  the same load again (now `b.ls BAIL`), the tree to the call's return, and the return
  (`ret_insns`: the restore, `ldr x11, [x16, #16]; str x11, [x3, #8L]`, the charge, `b`
  after the call). The bounds checks bail rather than trust the word; with `link_ok` none
  is taken (JS3', `btrecrun::lemma_link_run`). A recursion condition reads the word with the
  same load since BT-link S4 (above, "Recursion conditions").
- **State items** (`RegSet`, `RegIncr`, `RegSavePos`, `Save`, `Capture`, `SetStart`): stores
  into the variable words. `RegIncr` (BT-count) loads its count and a data word, `2^63 - 1`
  (`btsim::incr_cap`), and bails at or past it, so that every register stays below `2^63`:
  `ldr x11, [x3, #8*R]; ldr x15, [x3, #8*D]; cmp x11, x15; b.hs BAIL; add x11, x11, #1`, then
  the store and its trail charge (`btsim::incr_insns`).
- **`Match`:** `match_ok` against the flags, then the end into `B_END` and status 1.
- **The entry's skip** (BT-F, BTK): the first-unit skip from the entry, 16 units a step with the
  vector forms. It is proved to skip only starts whose attempt fails.

### 3.6 Limits

The native code never decides a limit error. It counts what VS8 bounds the VM's limit errors by:
- **calls:** `vm_run_c`'s fuel. That is one call per VM instruction step, charged for a whole
  straight-line block at its head (`subs w8, w8, #k`), plus one per backtrack onto a repeat's
  choice point;
- **heap:** the VM's frame bytes per push, and the trail bytes per variable write under a frame.

Any limit, and a full frame region, bails, and the VM then runs the attempt from the state and
budget it was handed. So every `MATCHLIMIT`, `DEPTHLIMIT` and `HEAPLIMIT` a caller sees is the
VM's. The credit is chosen so that `exec_room` holds of it (`vm::bt::credit`): a native answer
is one the VM's limits would not have stopped (`exec::lemma_exec_room`, `no_limit`). For a
program with an unnamed verb (BT-verbs) the same holds over the run with verbs, `vm_run_cv`,
which the VM path explains its limit errors by for such a program: the attempt ends within the
credit (`btcall::ends_cv`), so `exec_room` of the credit leaves no limit error at any fuel that
run has not ended within (`exec::lemma_exec_room_cv`, `vm::bt::no_limit_cv`, which
`native_attempt`'s verb clause ensures; `vm::bt::lemma_native_is_the_vm_cv`). The C API checks it
under lowered match, depth and heap limits (`jit::tests::a_verb_s_code_keeps_the_vm_s_limits`).

A memo-planned program's native attempts (BT-memo) keep the memoizing VM's linear bound
(design 4.3, ABI-021) by a second cap on the credit (`vm::bt::memo_cap`, `memo_grant`): the
driver call's first attempt gets 1,000 + 16 x size match calls, and every later attempt
16 x size (`MEMO_SLICE`). Neither grows with the subject: a find-all loop of driver calls pays
at most 1,000 + 16 x size per call and 16 x size per later attempt, linear in the subject; a
generic bail under a credit the cap lowered turns the call's native attempts off, and the
memoizing VM takes the rest. (An earlier revision's first cap, 1,000 + size x the span to the
subject's end, made such a loop over short blow-ups ahead of a long tail quadratic:
`jit::tests::a_memo_program_s_find_all_loop_is_linear`, which counts the credit each call's native
attempt is granted, `Regex::bt_memo_credit`, rather than timing the loop.) The cap needs no state across attempts: a field added to `MatchState` for a running
allowance raised `Machine::repeat_tail`'s rlimit share from 59% to 77% and `assert::look_end`'s
from 59% to 74%, over the proofs' 65% rlimit ceiling. Under limits below upstream's defaults
memoization is off for the call and `exec_inner`'s native attempt takes the whole credit, as
for any program (`jit::tests::a_memo_program_s_code_keeps_the_vm_s_limits`).

The frame region is native scratch, not counted against the heap limit. It starts at 64 KiB and
grows 16x per bail, to 16 MiB (3 MiB for frames of more than 20 words; 4x to 4 MiB in
an earlier version), and no larger than the call's credit of frames allows (the next multiple of 64
KiB
past the credit's frames), so a heap-limited caller is not left with a region the code
can never fill. So there is no `PCRE2_ERROR_JIT_STACKLIMIT` analogue (ABI-008).

### 3.7 When code is made and when a call takes it

- **Making the code.** `pcre2_jit_compile` records the mapper. A match call after it that
  reaches the VM makes the code (`vm::bt::bt_ask`), never the first, and only once the calls
  that reached the VM since the first have done `vm::bt::MAKE_WORK` units of work:
  500, counted as the fast tier counts it, 6 a call and one a unit of the subject past the
  start. A call that cannot run native code (`PCRE2_NO_JIT`, partial matching, a callout
  handler beside callout points) neither counts nor makes. A pattern matched less pays for no
  code (a make costs 40 to 80 us); a long-lived one runs at most that much work on the
  VM first, about a fifth of a make's worth (a tier-up's budget, 2500, cost a pattern living
  a few hundred calls up to 27%). The make call need not take a native attempt: the calls
  after it may, and the lean entry's native search answers even where no attempt would start
  (`(\x{23a})\1x` over ASCII: about 30 ns a call native, 54 on the VM), so no call is
  skipped for its subject. The differential harnesses (the differential fuzzer, ci/conformance-diff.sh)
  build the library with the `bt-eager` feature, which turns the gate off, so their few calls a
  pattern still compare the native code with upstream; no shipped build has it. Test builds turn the gate off by default
  (`Regex::bt_make_gate_for_tests`), so their code is made on the second call that asks. The
  code is made for:
  - an 8-bit program that the encoder takes (with memo points or not, since BT-memo);
  - every instruction a specified one (anchors and word boundaries among them), a state item, a
    case-sensitive `Backref` or part of a one-step lookaround (BT2a; in UTF mode, one
    `vm::bt::utf_looks` admits, VS-look-U), or part of an atomic group or of a lookaround the
    state model runs as a group (`spec::group_inst`, `specified_cg`; BT-group), outside
    UTF mode or, in UTF mode, in a program of the plain route (BT-lbu; BT-atomic-u) or in any
    program with no recursion (an atomic group since BT-atomic-u-cv,
    a lookaround group since BT-look-cond-u S1),
    or an unnamed verb or `(*THEN)` marker (`spec::verb_kind`,
    `specified_cv`; BT-verbs) in a program with a context map (`btscope::ctx_map`),
    outside UTF mode or, in UTF mode, with the bail class where there is no recursion
    (`btutf::verbs_u`; BT-verbs-u; a `(*THEN)` inside an alternation since its second
    part; a lookaround group beside the verbs since BT-look-cond-u S1; a verb
    inside a lookaround group or a condition's assertion since BT-look-cond-u S3), or
    a caseless `Backref` outside UTF and UCP mode (`spec::refi_inst`, `specified_cv`;
    BT-ref-i), or outside UTF mode under UCP (`spec::refu_inst`; BT-ref-iu), or, in UTF mode outside
    UCP mode without `CASELESS_RESTRICT`, one
    `vm::bt::utf_looks` admits (`spec::refu_inst`, `btutf::ref_ok_u`: no Turkish casing, the
    tables' ASCII lower case; code with the bail class only, BT-ref-iU), or a
    conditional group on the capture state (`spec::cond_inst`, `specified_cv`; BT-cond)
    in a program with a context map, or a counted group's test or an empty-iteration check
    (`spec::count_inst`, `specified_cv`; BT-count) in a program with a context map, both
    outside UTF mode or, in UTF mode, with the bail class in a program with no verb,
    `(*ACCEPT)`, recursion, group lookaround or assertion condition (BT-u-cv; beside an atomic group
    since BT-atomic-u-cv, beside the verbs
    `btutf::verbs_u` admits since BT-verbs-u, beside lookaround groups the
    state model runs as groups, `spec::look_g_at`, in a program with no recursion, since
    BT-look-cond-u S1, as in `(?=ab|ac){2}c`, enclosing a verb since S3), or an assertion condition
    outside UTF mode (`spec::look_c_inst`, `specified_cv`; BT-look-cond) in a program
    with no verb and no recursion, laid out with a context map, or, in UTF mode with the bail
    class, a lookahead-kind one in a program with no recursion (BT-look-cond-u S2a;
    a lookbehind condition whose alternatives differ in length among them, compiled as a
    lookahead-kind condition around lookbehind groups, section 3.5), or an
    unnamed `(*ACCEPT)`
    outside UTF mode (`spec::accept_inst`, `specified_cv`; BT-accept) in a program with
    no recursion (beside verbs or not, BT-accept-b) or, outside every lookaround, in a
    program with recursion whose calls all return through one group's end (`btsim::acc_rec_ok`;
    BT-accept-rec), laid out with a context map, or a recursion condition in a program
    with recursion (`spec::cond_r_ok`, `specified_cv`; BT-cond-R), outside UTF mode or,
    in UTF mode, with the bail class beside what BT-u-rec takes (BT-condR-u), laid out
    with a context map, or the start of a non-atomic positive lookaround outside UTF
    mode (`spec_napl::look_n_inst`, `specified_cv`; BT-napl) in a program whose verbs `spec::rv_verbs` takes (BT-napl-verb) and with no
    `(*ACCEPT)` outside a lone non-atomic body (`spec_napl::acc_n`; BT-napl-accept),
    recursion, assertion condition or negative group lookaround (a positive one
    since BT-napl-g) that the witness invariant
    covers (`spec_napl::napl_prog`), laid out with a context map and the closed site, or,
    in UTF mode with the bail class, a non-atomic lookahead's, or a non-atomic lookbehind's
    of at most 32 characters behind the wide guard (BT-napl-u part d, N-lb-0 and N-lb-w), in a
    program with no recursion and no verb but an unnamed `(*COMMIT)`,
    `(*PRUNE)` or `(*SKIP)` outside every negative lookaround and assertion condition
    (`vm::bt::utf_looks`, `spec_napl::napl_u`, `spec_scs::verbs_cps_only`; BT-napl-u part c; those
    verbs since BT-look-verb-u), or the
    start of a variable-length lookbehind outside UTF mode (`spec_vlb::look_v_inst`,
    `specified_cv`; BT-vlb) in a program with no recursion, no verb of any kind and no
    non-atomic lookaround that the witness invariant covers (`spec_vlb::vlb_prog`), laid out
    with its retry sites, or the start of a scan_substring outside UTF mode
    (`spec_scs::scs_at`; BT-scs) in a program whose every instruction
    `spec_scs::scs_inst` takes (`btscs::scs_prog_x`: no backreference, group, verb but
    an unnamed `(*COMMIT)`, `(*PRUNE)` or `(*SKIP)`,
    `(*ACCEPT)` or other lookaround; anchors and word boundaries, conditions on the capture
    state, counted groups and one-step lookaheads, case-sensitive backreferences
    (BT-scs-ref), one-step lookbehinds but the wide guard's, positive group
    lookarounds), without the bail
    class, or, in UTF mode with the bail class, in a program with no recursion and no verb
    but an unnamed `(*COMMIT)`, `(*PRUNE)` or `(*SKIP)` outside every negative lookaround and
    assertion condition (`vm::bt::utf_looks`, `spec_scs::scs_u`; BT-scs-u route;
    positive group lookbehinds too since BT-scs-lbg-u; those verbs since
    BT-look-verb-u), laid out with the closed site,
    the restore site and `Shape::x12`; its code answers only with `PCRE2_NOTEOL` off, so such a
    call under `PCRE2_NOTEOL` runs the matcher (`vm::bt::attempt_in`, JS8);
  - at least one state item, lookaround, group, verb, caseless backreference, condition,
    assertion condition, counted group's test, empty-iteration check or `(*ACCEPT)`;
  - or none of these, a stateless program (`btstateless::stateless`: every instruction a
    local item, an anchor, a word boundary, a control item or a `RepeatOne` over a local
    item that moves; BT-stateless) with no memo points: its code serves the native
    searches only (`Bt::stateless`; its per-attempt routes leave the attempt to the VM), and
    a stateless program with memo points, which both searches refuse (BT-memo), gets none
    (`vm::bt::make`) and keeps the VM's routes.

  A program with a `(*SKIP:NAME)` makes code (BT-skipname, section 3.10) beside a
  mark-setting verb, outside UTF mode or (BT-verbs-mu) in it in a
  `btutf_mark::mark_u` program laid out with the bail class (one skip name),
  with no lookaround or `(*ACCEPT)` (recursion beside it since BT-skipname-rec,
  and in UTF mode since BT-verbs-mur), where
  each one's name is a `(*MARK)`'s (`btskipn::skip_marked`) or every one names the
  same mark (`spec::one_skip_name`; BT-skipname-ign: one whose name no `(*MARK)` has
  is ignored, the attempt backtracking on below it, in a program with no unnamed `(*SKIP)`,
  `btskipn::no_plain_skip`); a
  search that finds no mark of its name bails, and an attempt that ignores `(*SKIP:NAME)`s
  (`MatchState::skip_ignore`) or that upstream never re-runs (`MatchState::no_rerun`:
  anchored, or `PCRE2_FIRSTLINE` at a newline) is the matcher's. So is a program with
  the compiler's mark hider, the unnamed `(*MARK)` that ends each iteration of a `*+`,
  `++` or `{n,}+` group in a pattern with a `(*SKIP:NAME)` (design-verbs.md item 4): it
  has no verb kind (`btscope::verb_kind_mx`). Any other program with one
  is the matcher's.
  A pattern matched once pays for none.
- **Taking a call.** A call takes the native attempt or search when:
  - it asked for native code (not `PCRE2_NO_JIT`, not partial);
  - the attempt runs over the whole subject;
  - the code's skip, if it has one, takes the attempt's unit;
  - the limits leave a credit of more calls than the program has instructions
    (`btcall::calls_ok`).

  A program with a lookaround or a group takes the native attempts, but neither native search
  (`vm::bt::Bt::looks`); an attempt's answer meets the witness invariant through
  `exec::lemma_attempt_ran_c_wt`, which takes `specified_cg` programs by
  `witness::lemma_run_g_matched`. A program with a verb (outside UTF mode, or in
  it where every verb is one `btutf::verbs_u` admits, with the bail class: BT-verbs-u) takes the native attempts the
  same way, and the lean entry refuses it as it does lookarounds (`vm::bt::has_look`, which
  `driver::LeanWords::new` keys on). `bt_ask` leaves the lean entry's `ready` unset for every
  program the entry refuses on the program alone: one with `Bt::looks`, a compile-time
  `PCRE2_ANCHORED`, `PCRE2_FIRSTLINE`, `PCRE2_ENDANCHORED` or `PCRE2_MATCH_INVALID_UTF`, or
  slots and registers whose bytes overflow (`vm::bt::lean_program`), so its `pcre2_jit_match`
  calls go straight to the matcher, without the entry's gate and set-up.
  `vm::bt::native_attempt` decodes an attempt a verb ended
  (status 0 with a verb code in `B_AT`, section 3.2; `btcall::verb_outcome`) into the VM's
  `Outcome::Commit`, `Prune` or `Skip { to }` (a `(*SKIP)` position past the subject answers
  nothing, and the VM takes the attempt), and states `attempt_ran_cv` of it
  (`btcall::lemma_verb_searched_at`, from `verb_searched`); a native match meets the witness
  invariant through `exec::lemma_attempt_ran_cv_wt`, by `witness::lemma_run_v_matched` over
  `vm_run_cv` (a verb's choice point never resumes its configuration, `choice_reach_g`). The driver
  acts on the outcome exactly as on the VM's. The driver's start optimizations (SO1) are proved for
  `specified_c` programs only, and the lean entry's search has no literal prefilter, which the driver's
  attempts keep. So `pcre2_match` and `pcre2_jit_match` both run their starts one native
  attempt each.

  Such a program (per attempt only, `Bt::looks`) whose calls the VM answers the plain way
  (`Program::plain`, `engine::plain_route`) keeps the plain route: `driver::run_plain`
  turns away only a program with a native search, sets `state.bt.on` and clears it on every
  exit, and tries `vm::exec::plain_native` (`vm::bt::native_attempt`) at each start before
  `vm::exec::plain_run`; a bail (`None`) leaves the attempt to the VM. The VM's machine is
  built (`vm::exec::plain_machine`) only at the first attempt that bails, so a call whose
  attempts all answer natively builds none. `vm::exec::plain_prep` (each start
  until then) and `Machine::plain_next` (each start after) ensure the native attempt's
  premises (`start_sized`, `attempt_unset`, `bounds_fit`, one match call charged since the
  budget's reset, `exec::charged_once`; `exec::plain_ready` gathers them), and `plain_native`
  ensures the witness invariant of a match (`wt_outcome`, by `lemma_attempt_ran_c_wt` or
  `_cv_wt` as `exec_inner`), its slots inside the subject and the state unchanged but for its
  `bt` on a bail. It takes the machine's state and budget, not the machine, which would keep
  the VM's run (inlined into `engine::plain_route`) in memory. WB2's tally takes a native
  attempt as one attempt with no VM work. The full route cost such a call about 110 ns more
  than the plain one, more than the native attempt saves. Before the machine is built, the
  attempt is `vm::exec::plain_native_ov` (`vm::bt::native_attempt_ov`), whose match leaves its
  slots in the native block (`bt::block_answer`), and the driver writes the ovector from there
  (`driver::fill_ovector_block`, as `run_lean`), with no copy into the state.

  A UTF program with the bail class in its class map runs over any subject, bailing at the
  first unit at or above 0x80 it reads: in the search, the VM takes that start and the search
  resumes natively after it; in an attempt (`vm::bt::native_attempt`), the VM
  takes that attempt. A caseless `Backref`'s loop (BT-ref-iU) bails the same way at a group's
  unit at or above 0x80, or at a subject's unit at or above 0x80 against `K`, `k`, `S` or `s`;
  a subject's unit at or above 0x80 against any other ASCII group unit is not a bail but a
  mismatch, and the loop backtracks natively: the copy it takes stays below 0x80, and
  only the read of a mismatched pair may be at or above it. Without the bail class it runs natively only through the search (BT-U),
  and the rest of the subject must be below 0x80 and at most `ASCII_MOST` units.

  A bailed attempt costs the native run and the VM's run of it, so a profile of the program's
  attempts (`vm::bt::note_wide`, in `wide`) turns a UTF program's code off, as if none was
  made (`bt_ask`; the lean entry's `ready` is cleared with it). For a program with a condition
  or a counted group (BT-u-cv, `Bt::verbs`), `native_attempt` leaves an attempt at a start whose
  unit is at or above 0x80 to the VM and counts it, counts every native run after it, wide
  when it bailed (status 3), and turns the code off when more than one in eight of a window of
  64 were wide. For a program of the plain route whose attempts are the driver's, one
  with a lookaround or an atomic group (`Bt::looks`: BT-lbu, BT-atomic-u) or memoization,
  whose bail is past its start, a native run that bails opens a window of 1024 runs
  (`WIDE_PLAIN_RUNS`), each
  counted after it, wide when it bailed, and the code is turned off when more than half of the
  window bailed; whether a window is open is read before the run
  (`vm::bt::wide_counting`), so a program whose runs never bail counts nothing. On words of
  which one in ten ends in a wide character, about one run in three bails (each start inside
  such a word does) and the code still gains; on one word in three, about two in three bail and
  it loses. The larger window keeps a run of bails from one word from deciding it. A window that
  keeps the code starts the next (for the plain route, at the next bail), so subjects that turn
  wide later still turn it off. Either way the call in which the profile decides takes no
  native attempt after that (`state.bt.on`). A UTF program that takes the native search (BT-F, such as
  `(\w+) \1`) is not profiled: its searches are not counted, and the attempt after a search
  bailed bails again, so counting those alone would see only bails and turn its code off after
  1024 wide characters over the code's life, on subjects where the search gains. Neither
  changes an answer: each only picks a path. The rule
  counts bails, not what they cost: `(?>.*\/)foo` over text with a wide letter in about ten
  bails in most runs, each soon after its start, and its code, which gained about 4% there, is
  turned off.

  A memo-planned program (BT-memo) takes the native attempts, neither native search nor
  the lean entry (`bt_ask` leaves its `ready` unset). While memoization warms up its attempts
  run out of line (`exec::attempt_warm`, and `attempt_memo`'s `Status::Warm` arm): there
  `vm::bt::native_memo` runs the code after the attempt's match call, within its cap (section
  3.6), and its answer ends the attempt as the VM's would (`warm_end`); its
  contract frames the memo table, its session and the class runs. Once memoization is on, the
  memoizing VM runs every attempt; once it is off for the call for lowered limits (a match or
  depth limit below upstream's defaults, the hardened profile's defaults among them),
  `exec_inner`'s native attempt does, with the whole credit, as for any program. Under partial
  matching memoization is off too, but `native_attempt` refuses every partial call
  (`attempt_in`'s `bounds.partial` test), so those attempts stay on the VM, as on main.
  The warm-up counts a native answer differently from the VM's run of the same attempt, an
  accepted and documented difference (JIT1-bt-memo, "Limit errors"): it
  counts as one match call, so memoization can switch on later, and `PCRE2_ERROR_MATCHLIMIT`
  can be reached on subjects longer than about 10^7 / size units where the VM alone answers;
  and its reach is its start or match end, not the furthest unit read, so memoization can also
  switch on earlier. Exact native charging, not built yet, would remove both.
- **Refusal and bail are silent** (JS8): the VM answers as if no code existed. So does a
  call whose match context has a callout function, on a pattern with callout points
  (BT-callout-nop): native code steps over a callout point as with no callout function,
  so the call runs the matcher, which calls it (`engine::run_vm` leaves `bt.on` off, and
  `matching::try_bt_lean` returns to the matcher; a pattern with callout points has no linear
  code).
- **A variable-length lookbehind's charges** (BT-vlb): a `LookEnd` whose body ended
  elsewhere than the assertion's start charges a call for each frame it pops and pushes back,
  and so up to 2 more than the VM's step (`spec_vlb::vlb_cost`, whose `walked_c` leaves out
  the lookbehind's retry frame and its mark). `btnative`'s relation allows it
  (`w32(x8) <= f`); at the match limit native code bails a little earlier and the VM answers
  (JS8).
- **`.` under `(*CRLF)`** (BT-crlf): outside UTF mode the code exists, but a native
  search does not run where the driver advances past a CR LF (`search_whole` asks
  `!crlf_advance`), so a stateless program such as `(*CRLF)a.b` keeps the VM's search; a
  program the driver runs per attempt (one with captures, `(*CRLF)(a).b`) takes the code at
  each start.

### 3.8 The checker profile (JS1, JS2)

The backtracking profile shares the linear profile's decoder and model.
- `check::Insn` and `check::step` carry both profiles' forms.
- `wf_bt` admits the profile's own (`check::bt_form`) beside the shared ones.
- `btcheck` has its own facts and certificate (`cert_bt`).

**JS1, `btcheck::lemma_cert_bt_safe`:**
- a subject load is below the current end x1, which is at most the length (BT-send: x1 moves
  only by `mov x1, x11` after `cmp x11, x1` or `cmp x11, x12` and a `b.hi` not taken, and the
  facts that read the old end are dropped), a class load below 256, and a fold table load (w10 or
  w11) at 320 to 575 past the class map (BT-ref-i);
- a block load is inside the block, and a block store only in the variable and result words;
- a frame store follows the push guard, and a frame load the pop guard or (BT-link) the
  link guard: `cmp x16, x4` and `b.ls` (x16 above the base, `g4`), `cmp x16, x7` and `b.hi`
  (at most the limit, `le7`), `and x9, x16, #7` (x9 is x16's low bits, `a9`) and `cbnz x9`
  not taken (x16 word-aligned from the 8-aligned base, `al16`), `sub x16, x16, #FS` (the frame
  below ends at most at the limit, `lk`; `al16` kept), then `cmp x16, x4` and `b.lo`; no
  shipped program uses it yet. The frame at x16 in the region (`fx`) also says x16 is a frame
  pointer (`btcheck::fp16`: word-aligned, x6, or a frame below x6), which x86-64's frame load
  needs, x6's own alignment being part of its relation (`xbtm::xbt_al`);
- every loaded value is arbitrary: a loaded position is bounded again before use, and a site is
  only compared.

**JS2, `lemma_cert_bt_steps`.** Every run returns within `(2W + 1) * A` steps, with
`A = n(len + 1) + 3n + 2`. A backward position move, or a back edge with no advance, needs the
credit `2 w8 + frames` to have fallen since the last such move. That is the VM's own bound (T5)
in native code: it is not linear in the subject, but no run outlasts its match limit.

**The mutants the checker must refuse** (`bttests::refuses_the_bt_encoder_s_mutants`). Each
breaks one rule:
- the push guard's `b.hi` dropped;
- the pop guard's `b.lo` dropped;
- the bound after a pop's `ldr x2` dropped;
- `mov x6, x16` dropped;
- a charge or its `b.lo` dropped;
- a block store into a call word;
- a status past 3;
- an unguarded subject load;
- a backreference loop's guard or advance dropped;
- an anchor's or `\b`'s probe left unguarded;
- a lookaround's first unit test unguarded, ahead and behind.

### 3.9 The simulation proof (JS3')

JS3' for this profile is proved, not checked: `btemit::emit` emits from templates that
`btvalidate` proves equal to `btsim`'s, and its postcondition gives `btsim::bt_code`.

- **The relation.** The machine state is related to the spec's configuration:
  - the pc at the instruction's head word;
  - x2 the position;
  - the block's variables the configuration's slots, registers and start;
  - the frames from x4 to x6 the spec's choice stack;
  - w8 and x13 the charges;
  - the memory and x1 the current subject view's, a prefix of the whole subject (BT-view); the next
    start needs the whole view, and only a layout that narrows the view
    (BT-scs) changes it, under `btnative::scs_sim`.
- **The lemmas.** There is one lemma per template, each a run equation against
  `spec_csm::vm_run_csm` from the search's last mark, through `btnative`'s aliases (`run_t`,
  `back_t`, `rep_t`; since BT-mark part 3, below). `vm_run_csm` is `vm_run_cs` (BT-verbs: the
  run with the static boundary over the layout's context map, which is `vm_run_c`'s image for a
  program with no verb, `spec::lemma_run_cs_c`) with the mark-setting verbs and the answer's
  marks; only `lemma_search` projects the answer back to `vm_run_cs`. Units and literals
  (`btrun`), repeats (`btrep`), anchors and boundaries (`btanchor`), case-sensitive
  backreferences (`btref`), caseless backreferences (`btrefi`), one-step lookarounds (`btlook`),
  atomic groups and the lookarounds run as groups (`btgroup`), the unnamed verbs and the
  `(*THEN)` markers (`btverb`), the UTF ASCII path (`btutf`), the next-start skip (`btskip`).
  `btnative` composes them by induction on the native steps, bounded by JS2.
- **The run with marks** (BT-mark part 3; JIT1-btmark3). The relation
  stands for `spec_csm::vm_run_csm`, `vm_run_cs` with the mark-setting verbs and the answer's
  marks, from the search's last mark (`btsim::BMem::last`), through `btnative`'s aliases
  (`run_t`, `back_t`, `rep_t`); in a layout with the mark's words `rel_core` adds that `B_LAST`
  holds that mark (`blast_ok`). Until the mark template lifts part 2's gate, a return and a
  verb's end compare the answer without its marks (`ret_ok`, `verb_t`), and `lemma_search`
  takes the run without marks from it (`btsim::lemma_code_no_mark`,
  `spec_csm::lemma_run_csm_cs`), so the answer below is still stated over `vm_run_cs`.
- **The answer.** `btcall::lemma_bt_native` states the result over the block:
  - status 1 is the leftmost start whose attempt (`vm_run_cs` from its start configuration)
    ends with the reported match, every earlier one ending with no match;
  - status 0 with no verb code in `B_AT` is every attempt failing; with a verb code (2^63 plus
    the kind, section 3.2's statuses) it is the start whose attempt a verb ended with that
    outcome (`btnative::vans`; a `(*SKIP)`'s position in `B_END`), every start before it failing,
    so a later attempt can still match (`(*SKIP)ab|.` on `xab`: the attempt at 0 ends with a skip
    to 1, and the driver's attempt at 1 matches);
  - status 3 is every attempt before `B_AT` failing;
  - status 2 promises nothing.
- **One run is enough.** `btcall::bt_ran` asks for a run of every instruction sequence the
  words decode as; the proof uses one, the certified instructions `bt_program_code` names.
  `btcall::lemma_bt_native_is` takes that one run, of instructions
  `btvalidate::bt_program_insns` names, and `btemit::emit` ensures `bt_program_insns` of its
  operations' placed code. So `op::bt::lemma_bt_native_of` (and `lemma_bt_kept_of`) state JS3'
  of one run of the emitter's operations, carried to the placed code by `lemma_a64_exec_b`:
  what another architecture's lowering of those operations supplies, with no encoding
  injectivity needed.

### 3.10 Layers

Each layer extends the VM spec first, then the native code over it. A JIT layer is proved
against `vm_run_c` only for the operations `vm_run_c` covers.

Additions are append-only per family: a family adds its own row here, its own paragraph
in 3.12 (a new paragraph, not the last one extended), its own bridge lemmas in `vm/spec.rs` as a
block of their own, its golden lines (2.5) and its own later statement of JIT1, and
changes no other family's. Two families landing at once then meet only where both append, and
the merge keeps both sides.

| layer | what |
|---|---|
| P0, P1 (VM) | `exec_attempt` answers as `vm_run_c`; VS8, every limit error bounded by `vm_run_c`'s fuel |
| BT1a, BT1b | the profile, its certificate (JS1, JS2), the validator's templates, JS3' for layer 1 |
| BT1c | the native attempt in front of the VM, mapped through `BtEncoded` |
| BT-U | a UTF program's ASCII path |
| VS-ref, BT3 | case-sensitive backreferences |
| BT-WB | anchors and non-UCP word boundaries |
| BT-F | the search in one native call, with the proved first-unit skip |
| BT-E | the lean entry ahead of the VM driver |
| BTK | the 16-unit skip, the lean entry's kept block |
| the bail class | status 3 for a start whose unit the code does not decide |
| VS-look | one-step lookarounds in the state model (`spec::look1_at`, `vm_run_c`'s look1 arm, `exec_inner`'s `specified_cl` clause) |
| BT2a | one-step lookarounds in native code, outside UTF mode (`btlook`; grep's and git grep's lookbehinds), off the driver's search |
| BT2a-U, the route | a UTF program's native attempts when its layout has the bail class (`vm::bt::native_attempt`), the route UTF lookarounds take |
| VS-look-U | one-step lookarounds of UTF programs: the state model's walk back (`spec::back_from`, `lemma_look1_utf_ascii`), the read-set bridge's lookaround step (`btutf::lemma_look1_view`, `btcut::lemma_look1_cut`), and the template's bail compares and lookbehind guard (`btlook`) |
| BT-group | atomic groups and the lookarounds the state model runs as groups (`spec::look_g_at`) in native code, outside UTF mode: the marks' sites (`btsim::marks_ok`), the scan, start, end and resume templates (`btsim::group_insns`, `mark_res_insns`), their run equations (`btgroup`), certificate facts (`btcert`) and JS7 (`btlowered`); `bt_covered` takes `specified_cg` programs, off the driver's search (`Bt::looks`) |
| BT-verbs | the unnamed verbs and the `(*THEN)` markers in native code, outside UTF mode: the native simulation over `spec::vm_run_cs` for every program (`spec::lemma_run_cs_c` for those with no verb and, since BT-cond, no conditional group: `spec::plain`), the context map its builder proves, built once per program (`btscope::ctx_map`, `vm::bt::bt_covered`), the templates (`btsim::verb_insns`, `verb_res_insns`, `bscan_insns`, `repush_insns`, `vend_insns`), their run equations (`btverb`), certificate facts (`btcert`) and JS7 (`btlowered`), `btcall::verb_searched` over `vm_run_cv`; the route: `bt_covered` takes verb programs outside UTF mode with a context map (`specified_cv`), off both native searches and the lean entry (`Bt::looks`, `has_look`), `native_attempt` decodes the verbs' outcomes (`btcall::verb_outcome`, `attempt_ran_cv`) within the VM's limits (`no_limit_cv`), and a native match meets the witness invariant (`witness::lemma_run_v_matched`, `exec::lemma_attempt_ran_cv_wt`) |
| VS-ref-i | caseless backreferences outside UTF and UCP mode in the state model: the unit compare through the tables' lower-case map (`spec::refi_inst`, `refi_end_c`, `literal_i_spec`), `exec_inner`'s `specified_cv` clause; native code in BT-ref-i |
| VS-ref-iU | caseless backreferences in UTF and UCP mode in the state model, under `CASELESS_RESTRICT` too: the character walk up to Unicode case folding (`spec::refu_inst`, `refu_end_c`, `refu_walk`, `caseless_eq_spec` over the unicode crate's other case and caseless sets, Turkish casing), `exec_inner`'s `specified_cv` clause; native code in BT-ref-iU for the UTF ones its bridge carries (not under `CASELESS_RESTRICT`, which `bt_scan` keeps refusing) |
| VS-cond | conditional groups on the capture state in the state model (`(?(n)`, `(?(<name>)`, relative, a duplicated name's list; VS4i): `spec::cond_inst`, `cond_next_c`, `vm_run_cv`'s `Cond` arm, `recurse::condition`'s contract, `exec_inner`'s `specified_cv` clause; the recursion conditions stayed out until VS-cond-R (below), and the assertion conditions did until VS-look-cond-b (below), and native code kept refusing `Cond` (`no_cond`, which `bt_scan` ensured and `spec::lemma_run_cs` asked for) until BT-cond |
| VS-count | counted group repeats' tests (`Repeat`) and group repeats' empty-iteration checks (`NullCheck`) in the state model (VS4j): `spec::count_inst`, `count_next_c`, `vm_run_cv`'s arm, `Machine::counted`'s and `step`'s contracts, `exec_inner`'s `specified_cv` clause; native code kept refusing them (`no_count`, which `bt_scan` ensured and `spec::lemma_run_cs` asked for) until BT-count |
| BT-cond | conditional groups on the capture state in native code, outside UTF mode (JIT1 statement 27): `vm_run_cs`'s and `ctx_moves`' `Cond` arms (`lemma_run_cs` without `no_cond`, still with VS-count's `no_count` until BT-count lifted it; `lemma_run_cs_c` asks for `no_cond`), `spec::plain` (no verb, no `Cond`) splitting the answers over `vm_run_c` from those over `vm_run_cv`, a `Cond` program laid out as a verb program (context map, `BtLayout::verbs`), the template (`btsim::cond_insns`: each group's two slots, six words) and its run equation (`btcond`), certificate facts (`btcert::lemma_body_cond`), the flags rule and JS7; the route: `bt_scan` takes `cond_inst` outside UTF mode, `bt_covered` builds its map, `has_look` keeps it off both native searches and the lean entry, `native_attempt`'s `vm_run_cv` path answers |
| VS-recurse | recursion in the state model, the spec step (VS4k): `spec::ChoiceC::Rec` (a call's or a return's mark), `rec_open` (the innermost active recursion, read off the stack), `ret_step`, `ret_config` (the caller's slots but the return list's, its registers, after the `Recurse`), the fuel costs `call_cost` and `ret_cost` (VS8), and `vm_run_cv`'s `Recurse` and `GroupEnd` arms, pinned by `lemma_recurse_example`; native code refuses both (`no_recurse`, which `bt_scan` ensures and `spec::lemma_run_cs` asks for). this stage admitted neither into `specified_cv`; VS-recurse-b (VS4l) admits both under `rec_ready`, at first with no `Verb` (`no_cut`), so VS4k's documented model/VM `verb_boundary` difference reached no admitted program, and its second slice removed that difference before admitting verbs |
| VS-recurse-b, first slice | recursion in the VM's run (VS4l): `specified_cv` admits `Recurse` and `GroupEnd` in programs that cut no stack (`spec::rec_ready`, `no_cut`); the run invariant `recurse::rec_inv` (`exec::rec_ok`) ties `MatchState::recursion` and the ext stack's call records to the snapshots' recursion marks; the contracts `called`, `group_ended`, `restored`, `rec_backed`; a recursion's turn takes `turn_u` units of fuel (VS8); `exec_inner`'s `specified_cv` clause covers those programs. Native code still refuses both (`no_recurse` in `Bt`'s invariant and `has_look`'s `specified_c` clause). Cuts across a call stay VS-recurse-b's |
| VS-recurse-b, second slice | verbs in programs with recursion (VS4l, items 7 to 9): `spec::verb_boundary` stops at an open call's mark and scans a returned recursion as `verb_boundary_in`, as `verbs::boundary` does (proved for recursion frames through `frame_boundary`, `_in` and `boundary_at`); `verbs::unwind` keeps `exec::rec_ok` frame by frame (`lemma_rec_ok_drop`); `no_cut` no longer refuses a `Verb`, so `specified_cv` admits 106 of the census's 160 recursion programs. The static boundary lemmas of the native bridge ask for `no_recurse`. Atomic groups and lookarounds beside recursion stay VS-recurse-b's |
| VS-recurse-b, third slice | calls' levels, the premise for atomic groups and lookarounds beside recursion (VS4l, items 10 to 13): the chain map `levels::chain_ok` (each instruction's open openers and called groups' nodes), the state model's level invariant `levels::lv_run` kept by each kind of step (`lemma_lv_go`, `_push`, `_open_step`, `_close`, `_call`, `_ret`, `_pass`, `_pop`, `_rep`, `_past_look`), and at a group's end the balanced cut (`lemma_lv_close`, `lemma_rec_open_bal`) that keeps the VM's register right (`recurse::lemma_rec_inv_cut_bal`). The census mirror finds a chain map for all 130 of the kinds' programs with every return list the program's. Spec and proof only: `specified_cv` is unchanged, and wiring the invariant into the VM's run (the admission) stays VS-recurse-b's |
| VS-recurse-b, fourth slice | atomic groups and lookarounds beside recursion, the admission (VS4l, items 14 to 18): `spec::rec_ready` asks for `levels::chained` in place of `no_cut`; the level invariant rides the VM's run (`levels::lv_sn` in `run_inv_c`, `backed_to_c` and `run_c_on`, `lv_st` in `backed_on_c` and `back_inv_c`), kept by each turn (`exec::lv_turned`) and backtracking site; an atomic group's or a lookaround's end keeps the records (`lemma_lvs_close`, `exec::lemma_rec_ok_cut_bal`); the group contracts say `same_ext`, `assert::frames_g` takes recursion frames and `verbs::rec_cut_free` is gone. `specified_cv` admits 130 of the census's 160 recursion programs. Native code still refuses recursion |
| VS-look-cond, the spec step | assertion conditions (`(?(?=..)`, `(?(?!..)`, `(?(?<=..)`, `(?(?<!..)`) in the state model (VS4m): `spec::look_c_at` (a lookahead or, outside UTF mode, a lookbehind of one length), `cond_step` (the condition's mark pushed at its `LookStart`; at its `LookEnd` the stack cut and on at the mark's position past the `LookEnd` or to the "no" branch, the match start put back; a lookbehind too near the floor where a failed body goes), `vm_run_cv`'s group arm where `group_step` is `Stuck`, and `vm_back_cv`'s `mark_cond` arm (a positive condition's failed body to its "no" branch), `verb_boundary` stopping every unnamed verb at an enclosing condition's mark of either sign (as `verbs::look_stops`), pinned by `lemma_look_cond_example`, `_failed`, `_short`, `_behind`, `_short_floor` and `_verb`; `no_look_c` beside `no_recurse` where `vm_run_c` and `vm_run_cs` are related to `vm_run_cv`. `specified_cv` admits them in the second slice (below); native code refuses them (`inst_ok`, `Bt::lemma_inv`) until BT-look-cond (below) |
| VS-look-cond-b, the admission | the VM runs assertion conditions as `cond_step` says, and `specified_cv` admits them (VS4m): `spec::look_c_inst` (a `look_c_at` condition in a program with no recursion, its "no" branch past it); a condition's mark and open frame are `look_gc_at`'s (`mark_ok`, `frames_g`, `verb_frames`, `choice_reach_g`); `assert::look_end`'s `cond_ended` (the stack cut, on at `cond_target` at the entry position with the frame's recorded match start put back, `put_back`'s `start_put`), `look_start`'s `look_g_started` for a condition (`cond_at`) and `backtrack`'s `look_backed` (a positive condition to its "no" branch); the run induction's `stepped_k`, `lemma_turn_cond_start` and `_end`, `lemma_back_group_c`'s `mark_cond` case and the witness bridge's `lemma_cond_v_matched`, so `exec_inner`'s and `run_attempt`'s clauses cover the census's 48 programs (`look_cond_census`). Native code still refuses them: `bt_scan` ensures `no_look_c`, which `Bt`'s invariant carries (both dropped in BT-look-cond, below) |
| VS-accept, the spec step | an unnamed `(*ACCEPT)` in the state model (VS4n): `spec::accept_at`, `accept_to` (the scan for the innermost enclosing lookaround's mark or open call's mark, counting returns as `rec_open` does), `accept_ret` (the called group's `GroupEnd`, as `verbs::group_end`), `accept_step` (a lookaround ended as its `LookEnd` would, the match start put back; a return through the `GroupEnd`, the stack cut to just above the call's mark; at the top level an empty match `NOTEMPTY` forbids backtracks) and `accept_end` (the match, or under `ENDANCHORED` short of the end no match without backtracking), `vm_run_cv`'s arm, pinned by `lemma_accept_top`, `_empty`, `_look`, `_look_neg`, `_to_outside` and `_rec`; `no_accept` where `vm_run_c` and `vm_run_cs` are related to `vm_run_cv`. `specified_cv` admits it in the second slice (below), with no recursion; native code refused it then (`inst_ok`, `Bt::lemma_inv`), until BT-accept (below) |
| VS-accept-b, the admission | the VM runs an unnamed `(*ACCEPT)` as `vm_run_cv`'s arm says, and `specified_cv` admits it in a program with no recursion (VS4n): `spec::accept_inst`; `accept_step` ends the topmost lookaround's mark (`top_mark`, as `look_end`'s `find_open`; in compiled programs the enclosing one `accept_to` finds), as `accept_look` says; `assert::look_end`'s `accept_end_g` (`accept_ended`: a negative lookaround fails with its body undone, any other goes on to `accept_look_to` with the frame's recorded match start put back, `put_back`'s `start_put` with or without the mark) and `verbs::accept`'s `accept_stepped` (`frames_accept_to`, the VM's scan, equal to `accept_to` over the snapshots; `accept_matched` at the top level); the run induction's `stepped_a`, `lemma_turn_accept` and `done_cv` (an attempt ended by `(*ACCEPT)` with the match or, under `ENDANCHORED`, no match), so `exec_inner`'s and `run_attempt`'s clauses cover the census's 22 programs with no recursion (`accept_census`); the 7 with recursion waited on the return's move in the calls' levels (VS-accept-c, below). Native code refused it until BT-accept (below): `bt_scan` ensured `scan_kinds`, so `no_accept` (`lemma_scan_no_accept`), which `Bt`'s invariant and `native_attempt` carried and the witness bridge with verbs asked for |
| VS-accept-c | `(*ACCEPT)` beside recursion in the state model (VS4n-accept-c): `spec::accept_inst` is `accept_at`, so `specified_cv` admits an unnamed `(*ACCEPT)` in a program with recursion; a call's rule in `levels::chain_moves` asks that the `GroupEnd` an `(*ACCEPT)` returns through (`spec::accept_ret`) have the group's node last (`levels::acc_ret_ok`, checked by `btchain::acc_ret_x` and the census mirror); `verbs::accept_stepped`'s return case (`accept_returned`); `exec::lemma_turn_accept_ret` (the cut to just above the innermost call's mark keeps it, `spec::lemma_accept_to_open`; the run goes on at the `GroupEnd` in a level with no mark, `levels::lemma_lvs_accept_ret`) and the lookaround case's balanced cut beside recursion (`levels::lemma_lvs_accept_look`). `accept_census` admits all 29 of its programs. Proof and spec only; native code still refuses `(*ACCEPT)` beside recursion (`bt_scan`, `btsim::acc_norec`) until BT-accept-rec |
| VS-sr, the spec step | script runs' checks (`(*script_run:`, `(*sr:`, and the atomic `(*atomic_script_run:`, `(*asr:`, the same `ScriptRun` after an atomic group) in the state model (VS4o): `spec::sr_next` (on past the check where SC1's `sr_pass` over the window holds from the register to the position, or the start is at or past it; backtracking where it fails; `None` where the VM answers `ERROR_INTERNAL`), `sr_at`, `no_sr`, `vm_run_cv`'s arm, `lemma_run_cv_sr`, `script_run::lemma_sr_pass_window` and `lemma_sr_pass_one`, pinned by `lemma_sr_empty` and `lemma_sr_back`; `no_sr`, or the plainer run answering, where `vm_run_c` and `vm_run_cs` are related to `vm_run_cv`, so the native proofs' calls stand unchanged. `specified_cv` admits it in the second slice (below); native code refuses it (`inst_ok`) until BT-sr (since BT-sr, `inst_ok` takes it outside UTF mode: JIT1-bt-sr). The census's 21 programs (`sr_census`, `bt_census`: 12 kept off native code by it alone) are 17 in UTF mode and 4 outside it (testinput4, 8 and 4 of the 12), 17 of `specified_cv`'s kinds with it, none memo-planned; BT-sr is to cover both modes (outside UTF mode an 8-bit run always passes) |
| VS-sr-b, the admission | the VM runs a script run's check as `vm_run_cv`'s arm says, and `specified_cv` admits it in a program with no recursion (VS4o, items 5 to 8): `spec::sr_inst`; the arm takes `sr_cost` fuel (one, and one a unit from the start to the position, since the check charges a match call for each character it reads), so the limit clauses stand; `script_run::step`'s `sr_stepped` (on or back as `sr_next` says over the view, the configuration and stack kept, at most `sr_cost - 1` calls, a limit error the match limit within them; `walk_on`'s error and read bounds); the run induction's `stepped_sr`, `lemma_sr_facts`, `lemma_sr_errs`, `lemma_sr_inv_c` and `lemma_fail_err_sr`/`_inv_sr` (the turn over `turn_u` fuel, in `next_turn` and `fail_turn`) and the witness bridge's `lemma_sr_v_matched`, so `exec_inner`'s and `run_attempt`'s clauses cover the census's 17 programs, in both modes (`sr_census`, none with recursion). Native code still refuses it: `bt_scan` ensures `no_sr`, and `has_look`'s `specified_cv` clause asks for it; no native proof changed. (Superseded in part by BT-sr, JIT1-bt-sr: `bt_scan` ensures `r && p.utf ==> no_sr` and `r && !no_sr ==> no_recurse`, taking the check outside UTF mode in a program with no recursion; `spec::plain` asks for `no_sr`, so such a program is not plain and its code takes the driver's attempts under `specified_cv`.) |
| VS-X, the spec step | a lone `\X` (`ExtGrapheme`) in the state model (VS4p): `spec::xg_next` (GB1's `cluster::cluster_end` over the window from its floor: on at the cluster's end, backtracking where none starts), for a step's fuel (the step charges no match call), `xg_at`, `no_xg`, `vm_run_cv`'s arm, `lemma_run_cv_xg`, pinned by `lemma_xg_crlf` and `lemma_xg_back`; `no_sr && no_xg`, or the plainer run answering, where `vm_run_c` and `vm_run_cs` are related to `vm_run_cv`, so the native proofs' calls stand unchanged. `specified_cv` admits it in the second slice (VS-X-b); native code refuses it (`inst_ok`) until BT-X. The census's 28 programs with a `\X` (`xg_census`; `bt_census`: 6 kept off native code by it alone) are 19 in UTF mode and 9 outside it; 21 repeat it (`RepeatOne<ExtGrapheme>`, after the `\X` repeat's refinement), and the 6 (4 UTF, 2 not) are of `specified_cv`'s kinds with a lone `\X` |
| VS-X-b, the admission | the VM runs a lone `\X` as `vm_run_cv`'s arm says, and `specified_cv` admits it in a program with no recursion (VS4p, items 6 to 11): `spec::xg_inst`; `unicode::ext_grapheme`'s `xg_stepped` (no error, on or back as `cluster_end` says over the window, the configuration and stack kept, the cache kept sound); the Regional_Indicator cache carried by `Machine::kept_core`'s conjunct and `Machine::run`'s `ri_inv`; the run induction's `stepped_x` and `lemma_turn_xg`, a step's fuel; the witness bridge's `lemma_xg_v_matched`; `run_attempt`'s and `exec_inner`'s clauses, under `ri_ready` (a sound starting cache, which every match call's clear and each attempt's return contract give, VS4p item 9), cover the census's 6 programs, in both modes (`xg_census`, none with recursion). Native code still refuses it: `bt_scan` ensures `no_xg`, and `has_look`'s `specified_cv` clause asks for it; no native proof changed |
| VS-R, a lone `\R` | a lone `\R` (`AnyNewline`) in the state model, step and admission (VS4q): `spec::nl_end` (CR LF as one, else CR or LF, and under `BSR_UNICODE` VT, FF, NEL, LS and PS, over `char_at_spec`), `nl_next`, `vm_run_cv`'s arm for a step's fuel, `lemma_run_cv_nl`, pinned by `lemma_nl_crlf` and `lemma_nl_anycrlf_back`; `no_nl` beside `no_sr && no_xg` where `vm_run_c` is related to `vm_run_cv` (`vm_run_cs` steps a `\R` since VS-R-c, so the `cs` family asks only `no_xg`); `specified_cv` admits it in a program with no recursion (`nl_inst`); `unicode::any_newline`'s `nl_stepped`, the run induction's `stepped_nl` and `lemma_turn_nl`, the witness bridge's `lemma_nl_v_matched`; `Machine::fails_at_once`'s `\R` test proved to fail where `nl_end` finds none, in place of `lemma_specified_cv_no_newline`. `nl_census`: 11 programs with a `\R`, 1 of `specified_cv`'s kinds admitted (testinput2's `^\R`); 6 wait on `RepeatOne<AnyNewline>` (VS-R's second part, after the `\X` repeat's refinement) and 2 on a memo plan. Native code refused it until BT-R (JIT1-bt-nl): since BT-R `bt_scan` no longer ensures `no_nl`, `lemma_scan_no_nl` is deleted, and a lone `\R` outside UTF mode gets native code (testinput2's `^\R` moves); the UTF bridge's `cv_okl` still leaves it out |
| VS-cond-R | the recursion conditions (`(?(R)`, `(?(Rn)`, `(?(R&name)`) in the state model (VS4i-cond-r): `spec::cond_r_inst`, `rec_group_c` (the group of the call at `rec_open`), `cond_r_holds`, `cond_next_r` (`cond_next_c` away from them and in a program with no recursion's instruction), read by `vm_run_cv`'s and `vm_run_cs`'s `Cond` arms; `specified_cv` admits them in a program whose recursion it admits (`cond_r_ok`); `recurse::condition`'s and `innermost_group`'s contracts, `recurse::lemma_cond_r_reads` (the register and the record's group word agree with `rec_open` over the snapshots, from `rec_inv` and `lemma_rec_open_record`), `cond_stepped`, `stepped_d` and `lemma_turn_cond` over `cond_next_r`. `cond_census`: 10 of the 12 programs with a recursion condition admitted (the other 2 have no chain map). Proof and spec only; native code still refuses them (`bt_scan`) until BT-cond-R |
| BT-count | counted group repeats' tests (`Repeat`) and empty-iteration checks (`NullCheck`) in native code, outside UTF mode (JIT1 statement 28): `vm_run_cs`'s and `ctx_moves`' arms for both (`lemma_run_cs` and its companions without `no_count`; `lemma_run_cs_c` asks for it), `spec::plain` now also no `count_inst`, their programs laid out as verb programs (context map, `BtLayout::verbs`), the templates (`btsim::count_insns`: the count against two data words, a `Repeat`'s frame pushed as a `Split`'s, `ChoiceC::At` resuming at `count_res`; `incr_insns`: `RegIncr`'s first template, bailing at `incr_cap` so registers stay below `2^63`) and their run equations (`btcount`), certificate facts (`btcert::lemma_body_count`, `lemma_body_incr`, `lemma_res_repeat`), the flags rule and JS7; the route: `bt_scan` takes `count_inst` outside UTF mode, `bt_covered` builds its map, `has_look` keeps it off both native searches and the lean entry, `native_attempt`'s `vm_run_cv` path answers; memo-planned programs stay on the VM |
| BT-ref-i | caseless `Backref` outside UTF and UCP mode in native code: the fold table past the class map (x5 + 320, the tables' `lcc`, `btvalidate::fold_of`, `btsim::fold_ok`), the checker's new operands (`ldrb w10\|w11, [x5, x10\|x11]`, `add x10, x10, #imm`) and facts (`u10`, `u11`, `k10`, `k11`; JS1 bounds a fold load to 320..576), the template (`btsim::refi_insns`) and its run equation (`btrefi`, JS3' against `refi_end_c`), certificate facts (`btcert::refi_f`), JS7 (`btlowered::lemma_refi`) and the x86-64 operands (`op::x64::x64_op_bt`, `xbtm::xaccess_ok`); the route: `bt_scan` takes them (`specified_cv`; `bt_covered` adds the context map, empty without a verb), off both native searches and the lean entry (`has_look`), `native_attempt` answers over `vm_run_cv` for programs outside `bt_sc` (`lemma_native_answer_r`); a UTF program had none (`utf_looks`) until BT-ref-iU |
| BT-recurse, first slice | calls and called groups' ends in native code outside UTF mode, in programs with no verb, atomic group or lookaround (JIT1 statement 29): the templates (`btrecurse::call_insns`, `end_insns`, `rec_res_insns`: the call's mark pushed, the return's mark pushed then the scan down as `spec::rec_open` reads the stack, the compare tree over the calls into the group, the restore but the return list's slots, the repush loop), the calls' and returns' sites (`btrecurse::rec_sites`, `BtLay::c0`, `e0`), the builders proved to emit them, the certificate (`btreccert`, JS1 and JS2), JS7 and the flags rule; only `check::wf_bt`'s forms. The run equations (JS3', `btrecrun`: the call, the scan with `rec_open` of the frames left as its invariant, the compare tree, the restore, the repush, the no-return path, a mark's resume) against `vm_run_cs`'s new `Recurse` and `GroupEnd` arms, `vm_run_cv`'s (`spec::lemma_run_cs_nv` without a verb); `frame_enc`'s `Rec` arm; `spec::plain`, `btsim::lay_nc` and `vm::bt::utf_looks` now refuse recursion too. The route: `bt_scan` takes recursion outside UTF mode under `rec_ready`, with a chain map built and checked (`btchain`), and only where no group can call itself back with nothing consumed (`btchain::rec_loop_free`, so the VM's recursion loop check never fires) and no called group's end is reached again in its own call level (`btchain::rec_end_once`), `has_look` keeps it off both native searches and the lean entry, and `native_attempt`'s `vm_run_cv` path answers |
| BT-look-cond | assertion conditions in native code, outside UTF mode, in programs with no verb and no recursion (JIT1 statement 30): `vm_run_cs`'s and `vm_back_cs`'s `cond_step` and `mark_cond` arms (`spec::lemma_run_cs_nv` without `no_look_c`; `lemma_run_cs`, `_start` and `lemma_run_cs_c` keep it), `spec::plain` and `btsim::lay_nc` now also `no_look_c`, `ctx_moves`' condition arm; the templates (`btsim::group_insns`' condition arms: `gno` for a lookbehind too near the floor, `cend_insns` at the `LookEnd`, the match start put back from the mark's frame; `mark_res_insns`' positive condition to its "no" branch), the mark sites (`btvalidate::mark_sites`, `look_c_x`), the run equations (`btgroup::lemma_cend`, `lemma_behind_no`, `lemma_mark_resume`), certificate facts (`btcert::cend_f`, `lemma_group_cend`), the flags rule and JS7; `frame_enc`'s `Look` marks `look_gc_at`'s. The route: `bt_scan` takes `spec::look_c_inst` outside UTF mode with no verb or recursion beside it, `has_verb` and `ctx_of` lay it out with verbs, `has_look` keeps it off both native searches and the lean entry |
| BT-accept | an unnamed `(*ACCEPT)` in native code, outside UTF mode, in programs with no verb and no recursion (JIT1 statement 31): `vm_run_cs`'s `(*ACCEPT)` arm (`spec::lemma_run_cs_nv` without `no_accept`; `lemma_run_cs_c` takes it), `spec::plain` and `btsim::lay_nc` now also `no_accept`, `spec::no_rec_stack`, `lemma_accept_to_top`, `lemma_accept_to_norec`; the template (`btsim::accept_insns`: at the top level `acc_top_insns`, the match test with `ENDANCHORED`'s exit to the bail exit; inside a lookaround the `LookEnd`'s scan and site check, then the backtrack routine or `cend_insns` to `ctgt`), its data word the innermost enclosing `LookStart` (`btvalidate::encl_x`, `btsim::accept_ok`, `acc_alone`), the run equations (`btaccept::lemma_accept_step`, `lemma_acc_top`, `lemma_acc_end`, `lemma_no_rec`), certificate facts (`btcert::accept_f`, `lemma_body_accept`, `lemma_acc_top_cert`), the flags rule (`btemit::flags::lemma_accept`), JS7 and the builders (`accept_b`, `accept_ok_x`, `acc_len_x`). The route: `bt_scan` takes `spec::accept_inst` outside UTF mode with no verb or recursion beside it, `has_verb` and `ctx_of` lay it out with verbs, `has_look` keeps it off both native searches and the lean entry; `Bt`'s invariant and `native_attempt` drop `no_accept`. The witness bridge's arm (`witness::lemma_accept_v_matched`; `choice_reach_g` refuses a recursion's mark) |
| BT-accept-b | `(*ACCEPT)` beside unnamed verbs in native code (JIT1 statement 32): `spec::lemma_run_cs_accept`, `lemma_run_cs`'s `(*ACCEPT)` arm (the stack cut to below the topmost lookaround's mark, where control stood at its `LookStart`; on past the `LookEnd` in the map's move), so the `lemma_run_cs` family drops `no_accept`; `btsim::acc_alone` becomes `acc_norec` (no recursion's instruction alone); `bt_scan` refuses `(*ACCEPT)` only beside recursion; the template and its proofs are BT-accept's, unchanged. Not yet: the top-level `ENDANCHORED` end in native code (part 2, BT-accept-end below) and recursion (part 3) |
| BT-accept-end | the top-level `(*ACCEPT)` short of the end under `ENDANCHORED` in native code (JIT1 statement 33): `btsim::acc_top_insns`' exit goes to the drain (`drain_insns`: the pop guard to the backtrack routine, `mov x6, x16`, `b` back), so the frame region is empty when the backtrack routine takes the next start; the run equations (`btaccept::lemma_drain`, `lemma_core_empty`; `lemma_accept_step` lands at `Back` of the empty stack, `btnative::lemma_vm_back_none`), certificate facts (`btcert::drain_f`, `lemma_drain_cert`: the back edge past the pop's `paid`), the flags rule, JS7 and the builder (`accept_b`, `acc_len`: 23 words). Only existing forms; 29 of the accept corpus's searches that bailed now answer natively |
| BT-look-cond-v, first slice | assertion conditions beside unnamed verbs in native code, outside UTF mode, with no recursion, where no verb is inside a condition's assertion (JIT1 statement 34): a condition opens a context for its assertion (`spec::ctx_opener`, `in_look_g` and `ctx_bodies` over `look_gc_at`; `ctx_moves`' condition arm: the assertion and its `LookEnd` in the condition's context, past it and the "no" branch outside), `spec::lc_out_at` and `lc_verbs_out` in place of `no_look_c` in the static boundary lemmas and `lemma_run_cs_start` and its companions (`lemma_run_cs_group`'s condition arms, `lemma_back_cs`' `mark_cond` arm, and `lemma_run_cs_accept`'s condition arm beside BT-accept-b's); `btscope::ctx_map` and its checks build and check the new arm; `btsim::lc_alone` is `lc_verbs_out` (`btscope::lc_verbs_out_x`). The route: `bt_scan` takes a condition beside verbs where `lc_verbs_out_x` holds. No template or match-time code changed |
| BT-look-cond-v, second slice | verbs inside an assertion condition's assertion (JIT1 statement 35): `spec::look_stops_c` takes a condition of either sign (opaque), so `verb_scope` is the innermost negative lookaround run as a group or condition around the verb and the verb's resume template cuts to that condition's mark; `lemma_static_boundary` stops at a condition's mark, and `lc_out_at`, `lc_verbs_out`, `btsim::lc_alone` and `btscope::lc_verbs_out_x` are gone; `btscope::stops_x` and `btverb`'s scope lemmas follow. Headroom: `btemit::flags::lemma_resume_verb_at` split by the template's form, `btvalidate::inst_ok_x`'s verb and group arms in functions of their own, `bt_scan`'s loop facts in one quantifier. The route: `bt_scan` refuses a condition only beside recursion. No template or match-time code changed |
| BT-recurse-cut, first slice | recursion beside atomic groups, group lookarounds and one-step lookarounds in native code (JIT1 statement 36): `btchain`'s chain map takes every arm of `levels::chain_moves` (openers pushed, an `AtomicEnd` in its `AtomicStart`'s chain, a group lookaround's `LookEnd` in its body's), `btrecurse::rec_cut` is a verb only; the templates and their proofs are BT-recurse's and BT-group's, unchanged. `bt_scan` refuses a verb beside recursion, a call inside a lookbehind (`btchain::rec_loop_free`) and a `\K` with a call inside a lookaround (`btchain::rec_bsk_free`). Not yet: verbs beside recursion (second slice) and the two refusals (third). Counts: golden.txt's `bt` kind gains 18 programs, the route takes 8 of them. `golden::emit_all` calls `btemit::emit` with `btscope::ctx_of`, not through `bt_covered`, so it also pins the words of 10 programs `bt_scan` refuses past its loop: `rec_loop_free` (testinput1:4646, 4651, 4656, testinput2:2889, calls inside a lookbehind; testinput2:6629, the recursion loop), `rec_end_once` (testinput1:4932, 4937, 6288) and `rec_bsk_free` (testinput2:6437, 6443). No test runs native code for those 10; the route leaves them to the VM. The 8 it takes (testinput1:4270, 4874, 4945, 4972, 5921, 5936, testinput2:3871, 6493) are the census's and `recurse_code_answers_as_the_vm_over_upstream`'s (80 to 88 emitted) |
| BT-ref-iU | caseless `Backref` in UTF mode in native code, an ASCII path with a bail to the VM (JIT1-bt-ref-iu): with the bail class the loop reads both units of each pair into w9 and bailed at either at or above 0x80 (`btsim::refi_bail_insns`, `rliw`; no new form, operand or fact; BT-ref-iU wide narrows the bail to a group's unit at or above 0x80 or `K`, `k`, `S`, `s` against a subject's), JS3' with the bail exit and the read set (`btrefi::refi_rdf`, `btutf::ref_reads`, `refi_rd`), the bridge to VS-ref-iU's step through the read set (`btutf::lemma_step_ref`, `lemma_refu_ascii`, `lemma_eq_ascii` over `cg_pcre2_unicode::case::lemma_ascii_case`; the cut, `btcut::lemma_ref_reads_cut`); the route: `bt_scan` takes them outside UCP mode without `CASELESS_RESTRICT`, `utf_looks` where `btutf::refu_ascii` holds (no Turkish casing, the tables' ASCII lower case), none without the bail class (`utf_unlooked`), `lemma_native_answer_r` in UTF mode |
| BT-ref-iU wide | BT-ref-iU's loop decides an ASCII group unit outside `K`, `k`, `S` and `s` against a subject unit at or above 0x80 natively, as a mismatch (JIT1-bt-ref-iu-wide): the 15-word bail check (`btsim::refi_bail_insns`, `refi_bails`, `kkss`), `fold_ok`'s `fold_apart` under the bail class, `btrefi::lemma_refi_check`, `refi_rd`'s and `lemma_refu_ascii`'s wide case, JS7's constants (`templates::cmp_const`) |
| BT-recurse-v, first slice | `(*COMMIT)`, `(*PRUNE)` and `(*SKIP)` beside recursion in native code, outside UTF mode, where no negative lookaround or assertion condition encloses the verb (`spec::rv_verb`; JIT1-bt-recurse-v): `spec::static_boundary` of such a verb with no scope in a program with recursion is `spec::rec_open`, the open call's mark (`lemma_rv_vb`: `verb_boundary` is `rec_open` there; `lemma_rv_boundary`), and `lemma_run_cs_nv` takes `spec::rv_verbs`; the verb's resume template (`btsim::vrec_insns`) runs a `GroupEnd`'s scan round from level 0 and backtracks onto the call's mark it finds (the call fails), or ends the attempt with none (`btverb::lemma_resume_rec`, `btcert::lemma_vrec_cert` with `btreccert::round_fc`, `btlowered::lemma_resume_verb`, `btemit::flags::lemma_res_rec_at`). The route: `btrecurse::rec_cut` is a verb `rv_verb` does not admit, `bt_scan` refuses a verb beside recursion only there. Not yet: `(*THEN)` beside recursion (second slice), a verb inside a negative lookaround or condition beside recursion (third). golden.txt gains 7 `bt` lines, no other moves; `recurse_code_answers_as_the_vm_over_upstream` 88 to 95 emitted |
| BT-recurse-v, second slice | `(*THEN)` beside recursion in native code, outside UTF mode, where no lookaround encloses it and the program has no `ThenBranch` marker (`spec::rv_then`; JIT1-bt-recurse-then): `spec::static_boundary` of a `(*THEN)` with no scope in a program with recursion is `spec::rec_open`, as for the first slice's verbs (`lemma_rv_vb_then`: `verb_boundary` with `then` is `rec_open` there; `lemma_rv_then_scope`: no scope under the context map; `lemma_run_cs_nv` and its companions take `ctx_ok`); the template and its proofs are the first slice's (`btsim::vrec_insns`), unchanged. The route: `btrecurse::rec_alone_x` admits it (`rv_then_x`). Not yet: `(*THEN)` in a program with a `ThenBranch` marker beside recursion (a context invariant across the calls' levels), a verb inside a lookaround (for `(*THEN)`) or a negative lookaround or condition beside recursion. golden.txt gains 1 `bt` line (testinput2:3350), no other moves; `recurse_code_answers_as_the_vm_over_upstream` 95 to 96 emitted |
| BT-nounit | a local item no unit passes in native code (JIT1-bt-nounit): in a UTF program a caseless character above U+00FF or a class whose every member is above U+00FF, outside UTF mode a class no character is in (`[^\S\W]`); and a word boundary (`\b`, `\B`) under character tables with no word unit, whose test `class_map` refused the same way. Neither class map refuses such a test now (`btemit::class_map`, `btenc::encode`'s deleted `any_unit` check); its class set is empty (`btvalidate::lemma_sets_empty`), so its unit test loads the unit and its class, takes the bail class's check and branches to the fail label with no class compared, and in UTF mode the item fails below 0x80 as outside it (`btutf::lemma_no_unit_utf`); no template, form, operand or checker fact changes. One route is added: in UTF mode `vm::bt::make` builds no code for a program with such an item anywhere (`vm::bt::any_no_unit_x`), since an attempt that reaches it at a unit at or above 0x80 would bail there and run again on the VM. golden.txt gains 61 `bt` lines, no other moves. Not yet: caseless sets in UTF mode, UCP and Turkish casing (BT-nounit's later slices) |
| BT-u-cv | conditions on the capture state, counted groups' tests and empty-iteration checks in UTF mode (JIT1-bt-u-cv): a layout with verbs in UTF mode has the bail class, and with the bail class no verb and no `(*ACCEPT)` (`btsim::bt_code_u`, checked in `btvalidate::layout_base`); the read set follows `vm_run_cv` through the three instructions (`btutf::reads_ascii`, `lemma_reads_cnt`), which the templates keep (`btcond`, `btcount`: `way_reads` where they stated no bail class); the bridge over `vm_run_cv` (`btutf::cv_okl`, `lemma_run_view_cv`, `lemma_cv_ends`; `btskip::lemma_led_rejects_cv`; `btsim::lemma_code_nonutf_v`, `lemma_ctx_ok_same`); `btcall::lemma_verb_answers_u` answers `verb_searched` for the UTF program, and `bt_searched` states `cut_searched` for `plain` programs only; the route: `utf_looks` and `bt_scan` take the three in UTF mode, without the bail class a UTF program is `plain` (`utf_unlooked`), `native_attempt`'s answer over `vm_run_cv` in UTF mode (`lemma_native_answer_cv`); `native_attempt` leaves such a program's attempt at a start whose unit is at or above 0x80 to the VM, and a profile of its attempts turns its code off when more than one in eight of a window of 64 start there or bail (`note_wide`, `bt_ask`). Not yet: verbs, `(*ACCEPT)`, recursion, atomic groups, group lookarounds and assertion conditions in UTF mode |
| BT-recurse-lb | a call inside a lookbehind's body in native code, where the called group's call makes no further call (JIT1-bt-recurse-lb; BT-recurse-cut's third slice, its first part): `btchain::rec_loop_free` takes such a call where it refused every one (BT-recurse-cut), and ensures `btchain::lb_leaf`: for each call inside a lookbehind, a set of instructions holding its target, closed under the moves of a call level (`btchain::level_to`, which `level_moves` now ensures it follows) up to the callee's own `GroupEnd`, holds no call (`btchain::leaf`, decided by `leaf_x`); `level_to` takes an assertion condition's "no" branch (`cond_no`) as a move, as `zero_moves` does, though `bt_scan` refuses those beside recursion (`lc && rec`). A negative lookbehind takes the same rule (`(?<!b(?1))(a)`). So the VM's recursion loop check cannot fire there (the callee is active only inside a call of it, which runs no call), nor at any other call (no call runs while the position stands behind a lookbehind's start but those leaf calls). The templates, their theorems and the emitter are BT-recurse's, unchanged: golden.txt already held the 4 programs' words (BT-recurse-cut's row) and does not change. Still refused: a call inside a lookbehind into a group that calls again; a group holding a lookbehind that calls it does not compile (error 125). `recurse_code_answers_as_the_vm_over_upstream` 96 to 100 emitted |
| BT-vars | programs with more than 16 variables in native code (JIT1-bt-vars): `btenc::MAX_VARS` 16 to 495 and the groups' bound (`MAX_CAPS`) 7 to 246, in `btenc::encode`, `btvalidate::layout_base` and every contract that stated the old bounds (`btsim::bt_code_u`, `btemit::laid`, `BtLayout::sized`, `BtPlan`'s invariant, `btcert::lctx`, the run lemmas); `btrecurse`'s return and called group's end lengths for the larger restores; `btvalidate::plan`'s data cap keeps the block below 0x1000 words. No template, form, operand or checker fact changes. The route (`vm::bt::many_pushed_vars_x`): a program with more than 48 variables (`vm::bt::PUSH_VARS`) whose code may push a frame stays on the VM, where the copy of every variable at each push and pop would cost more. The census's 22 `encoder` programs are emitted; 21 move to native code |
| BT-reflist | a case-sensitive duplicate-name reference (`BackrefList`, `(?J)...\k<N>`) in native code (JIT1-bt-reflist): a list of one to 8 of the program's groups (`btsim::reflist_ok`); the template (`btsim::reflist_insns`) is BT-cond's group test for each group but the last (`rsel_insns`, `cgrp_insns`), whose set exit enters the last group's backreference template past its two loads with its own span in x15 and x14, then that template; JS3' against `spec::ref_first_c` and `ref_end_c` (`btref::lemma_reflist`, `lemma_body_reflist`, the case-sensitive run split at its loads, `lemma_ref_from`), JS1 and JS2 (`btcert::lemma_reflist_cert`), the flags rule (`btemit::flags::lemma_reflist`), JS7 (`btlowered::lemma_reflist`), x86-64 through the same operations; no new form, operand or checker fact. The route: `bt_scan` takes it (`spec::ref_inst` already named it). golden.txt gains 3 `bt` lines. A caseless list outside UTF and UCP mode is BT-reflist-i's (below); not yet: a caseless list in UTF or UCP mode |
| BT-accept-rec | an unnamed `(*ACCEPT)` outside every lookaround beside recursion in native code (JIT1-bt-accept-rec): `spec::accept_to` is the open call's mark there (`btaccept::lemma_accept_to_rec`); the template (`btsim::acc_rec_insns`) is BT-recurse-v's level, count and scan round (`btrecurse::scan_round` from level 0), the found call's frame put back (`repush_insns`) and a branch to the called group's `GroupEnd` (`btsim::acc_tgt`, every call's `spec::accept_ret`, `acc_rets`), which returns, or with no open call every popped frame put back (`btrecurse::repush_loop`) and BT-accept's match test; JS3' (`btaccept::lemma_acc_rec`, `lemma_acc_top_way`), JS1 and JS2 (`btcert::lemma_acc_rec_cert`, `acc_rec_f`; `lemma_acc_top_cert` from `hd` too), the flags rule (`btemit::flags::lemma_accept_rec`), JS7 (`btlowered::lemma_acc_rec_lowered`), x86-64 through the same operations; no new form, operand or checker fact. The layout: `btsim::accept_ok`'s `acc_rec_ok` (`btvalidate::acc_rec_ok_x`), `btenc::charges` makes every `GroupEnd` a head in a program with an `(*ACCEPT)` and recursion. The route: `bt_scan` drops `acc && rec`, `btrecurse::rec_cut` admits an unnamed `(*ACCEPT)`. The census's 7 programs move to native code. Not yet: an `(*ACCEPT)` inside a lookaround beside recursion (the two upstream cases where libpcre2 10.49 leaks `MATCH_ACCEPT`) and one whose program's calls return through different groups' ends |
| BT-recurse-bsk | a `\K` a call inside a lookaround reaches, in native code (JIT1-bt-recurse-bsk; BT-recurse-cut's third slice, its second part): `bt_scan` no longer refuses those programs (`btchain::rec_bsk_free` is gone), and `vm::bt::copy_match_cold`, the copy of a native attempt's match, bails (the VM runs the attempt) on a match whose start is before the start offset or past its end, where the VM answers `PCRE2_ERROR_BAD_BACKSLASH_K`, unless the program has `PCRE2_EXTRA_ALLOW_LOOKAROUND_BSK` (`bsk`), under which the VM reports that match and so does the attempt; it ensures `!bsk ==> so <= start <= end` of the match it copies. The native searches run no program with a lookaround (`Bt::looks`), so they need no check. No template, form, theorem or VM code changes; golden.txt already held the 2 programs' words (BT-recurse-cut's row) and does not change. `recurse_code_answers_as_the_vm_over_upstream` 114 to 116 emitted, its 2 error subjects skipped |
| BT-cond-R | the recursion conditions `(?(R)`, `(?(Rn)` and `(?(R&name)` beside recursion in native code, outside UTF mode (JIT1-bt-cond-r): the template (`btsim::condr_insns`, `45 + 2m` words) is BT-recurse-v's level and count and a called group's end's scan round from level 0 to the innermost open call's mark, a compare of its site with each site of a call into the condition's group or list (`btsim::condr_calls`, `ctree_insns`), and on either answer every popped frame put back (`btrecurse::repush_loop`) and on past the `Cond` or at its "no" branch; JS3' against `spec::cond_next_r` (`btcondr::lemma_condr_step`, from `lemma_rctree`, `lemma_rarm` and `lemma_condr_answers`: a found site is a call into the group iff it is among the compared ones, through `bt_code`'s one-to-one sites), JS1 and JS2 (`btcondr::condr_f`, `lemma_condr_cert`; `btcert::lemma_heads_mono` for the forward repush exit), the flags rule (`btemit::flags::lemma_condr_flags`), JS7 (`btcondr::lemma_condr_lowered`), x86-64 through the same operations; no new form, operand or checker fact. The layout: `btsim::condr_ok` (`btcondr::condr_ok_x`). The route: `bt_scan` takes `spec::cond_r_inst` outside UTF mode in a program with recursion (`spec::cond_r_ok`), and `btchain::rec_loop_free` reads the conditions (`cond_r_arm`, the first phase of `zero_moves`), `btchain::rec_end_once` refuses a condition reached again inside a repeat in its own call level, and `btchain::condr_reentry_free` one backtracking can reach again in its own call level (behind a choice, a repeat or a call; winning those back is later work). 6 of the census's 7 programs move to native code; golden.txt gains 12 `bt` lines. Not yet: UTF mode, and the 6 programs `rec_loop_free`, `rec_end_once` or the chain map refuse. (Superseded in part by BT-link S4: the template is the call link's load, `12 + 2m` words, and `rec_end_once` and `condr_reentry_free` are gone) |
| BT-end-route | a called group's end a loop reaches with nothing taken stays on the VM (JIT1-bt-cond-r, "Called groups' ends behind a loop"): `btchain::end_reentry_free` refuses a program where a `GroupEnd` is reached in its own call level (`level_moves`) from a loop (a `Split` or `Repeat` control reaches again in that level) through instructions that can take no unit, make no call and cut no frames (`zero_width_x`, which includes a repeat with no minimum, a lookaround and a backreference); `bt_scan` asks it after `condr_reentry_free`. No proof rests on it (refusing is always sound), and no template, layout or checker changes. `(?1)[yz](?(DEFINE)((?:x)*))` over N times `x` runs as main's VM does (main's native code was 5 times slower at N = 1000 and 19 times at N = 4000). The census loses testinput2's PHP-variable lookahead (161 native to 160), whose `segment` group's end follows its `\g<indices>*` loop with nothing between. Not yet: the scan as one load (a block word caching the innermost open call), and loops that reach a group's end through an item that takes a unit, a call, or an atomic group entered after the loop (`(?:x)*(?>q|)`) |
| BT-sr | a script run's check (`ScriptRun`) in native code, outside UTF mode, in programs with no recursion (JIT1-bt-sr): outside UTF mode every run of 8-bit units passes (`script_run::lemma_sr_pass_8bit`), so the check goes on at the position for `spec::sr_cost`; the template (`btsim::sr_insns`, seven words) loads the run's start from its register and charges one call for each unit up to the position, bailing to the VM when the calls run out (`btsr::lemma_sr_loop`, `lemma_body_sr`; `btcert::lemma_body_sr`, the back edge after the charge; `btemit::flags::lemma_sr`; `btlowered`). `inst_ok`'s arm asks for a verb layout with no bail class; `spec::plain` excludes script runs and `\X`, so their answers are over `vm_run_cv` and they take the driver's attempts; `vm::bt::utf_looks` refuses a script run (`bt_scan` already did in UTF mode). golden.txt gains 4 `bt` lines, no other moves. Not yet: UTF mode (a native script-table read), beside recursion |
| BT-u-rec | calls (`Recurse`) and called groups' ends (`GroupEnd`) in UTF mode, with the bail class (JIT1-bt-u-rec; BT-u-cv's second slice): `btrecurse::rec_ok` no longer refuses the bail class; the read set follows `vm_run_cv` through a call, a `GroupEnd` and backtracking onto a recursion's mark (`btutf::reads_ascii`'s and `reads_back`'s arms into `btutf_rec::reads_call`, `reads_end`, `reads_rec_back`), which the templates keep (`btrecrun::lemma_call_step`, `lemma_end_step`, `lemma_rec_resume`: `way_reads`); the bridge over `vm_run_cv` with recursion (`btutf_rec::cv_okr`, `lemma_run_view_cvr`, `lemma_cvr_ends`; `ret_step` reads no mode, `lemma_ret_step_mode`); `btcall::lemma_attempt_cv` takes such a program's run over the static boundaries through `spec::lemma_run_cs_nv`; `utf_looks` admits both instructions and refuses a recursion condition instead, and `bt_scan` takes them in UTF mode. Not yet: recursion conditions, verbs and `(*ACCEPT)` beside recursion in UTF mode |
| BT2b, BT4, later | other lookarounds (assertion conditions beside recursion or in UTF mode, variable lookbehinds, non-atomic ones), Unicode items, named verbs and `(*ACCEPT)`, recursion beside `(*THEN)` in a program with a `ThenBranch` marker or inside a lookaround, a verb inside a negative lookaround or condition, an assertion condition or an `(*ACCEPT)` inside a lookaround or whose calls return through different groups' ends, a call inside a lookbehind into a group that calls again, and verbs and `(*ACCEPT)` beside recursion in UTF mode (BT-recurse-cut's next slices; recursion itself in UTF mode is BT-u-rec's; a `\K` reached through a call inside a lookaround is BT-recurse-bsk's); callout points are native in either mode, beside recursion too (BT-callout-rec; BT-callout-u; BT-callout-ur) Not started. |
| x86-BT1 | the emitter's operations each of a kind x86-64 lowers, the landing pad first only, each branch inside (`op::x64::xkinds_bt`); the backtracking register map `op::x64::x64_map_bt` (x4, x7, x12, x17 in spill slots 0-3, which have no frame yet); JS3' of one run of the operations (`op::bt::lemma_bt_native_of`) |
| x86-BT2 | the scalar operations' x86-64 lowerings over that map: one lowering `op::x64::x64s` for both files (`xp` widened to x14-x16, which linear never names), the shared operations' refinement being linear's `lemma_x64_step` through a register renaming (`op::x64::xbt`), new per-operation lemmas for the seven backtracking-only ones (the immediate adds and subtracts, `AddReg`, `Mov`, `CmpReg`, the two charges), three new S-jit-2-x64 forms (`add`/`sub r64, imm32`, `sub r32, imm32`) and `mov` stores with an rsp base; `lemma_x64_step_b` and the run over `op::nrun` (`lemma_x64_run_b`); spill slots at rsp + 8k until x86-BT3 places them |
| x86-BT3 | the backtracking System V frame: one `Entry` and `Ret` lowering for both files (the linear prologue's save set, rbp, rbx and r12-r15, every callee-saved register either map names; rsp three words lower, not one: two spill words below the saved registers and the alignment word; the epilogue drops the same three, so it fits the backtracking frame, whose `Ret` x86-BT2 left unclaimed, and `lemma_x64_abi_bm` proves the callee-saved registers restored at it), so no profile argument. The backtracking file has no epilogue of its own: `xbt::lemma_x64_abi_ret_b` and `xbtm::lemma_x64_abi_bm` prove rbx, r12-r15, rbp, rsp and the return address's word as at entry at every backtracking `Ret`, so no spill word is popped, and a separate epilogue would be the same instructions. The linear x86-64 frame's bytes change with it (`sub`/`add rsp, 24`, the stack arguments at rsp + 80 and 88; the `x86-jit` feature is off); the aarch64 bytes do not; the spill slots (`op::x64::xspd`): x17 and x12 in the two spill words, x4 and x7 read in place from the call's stack arguments `top` (the region's base at entry) and `limit`, which nothing writes; `op::x64::xbt::xcall_bt` (the System V call of `BtEntry`) and `lemma_x64_abi_b` over `op::nrun`; the block's and the frame region's words (`[rcx + 8k]`, `[rax + 8k]`, `[r10 + 8k]` by `mov` with a disp32, `op::x64::xbtm`), apart from each other and the frame (`xbt_sep`), with the frame pointers word-aligned from the region's base (`xbt_al`, proved along the run from the certificate's facts); the transport over `op::bt::nexec_b` (`lemma_x64_exec_b`) and its frame (`lemma_x64_abi_bm`), which state at every operation the certified bound of its access at the x86-64 address (`xaccess_ok`, from `op::bt::lemma_cert_bt_safe_b`, JS1 over `nexec_b`) and JS1's write clause (`xwrites_bt`: block words in the store range, frame region words, the frame's own words); and the linear residue closed the same way (`op::lin::lemma_cert_safe_c`, `op::x64::xload::lemma_x64_loads_c`) |
| x86-BT4 | the vector skip's operations (`op::x64::xvec_op_bt`): `VConstPair` as two `movdqu` from r9 (x5, the class map) at `256 + 32k` and `272 + 32k` (`op::x64::xvpair`, no new form), and `VLoad`, the two exit ranges' `VRange`, `VMaskNarrow` and `VFirst` through the linear vector lowerings, which the map leaves in place; their refinement of `op::bt::nstep_b` (`op::x64::xbtv::lemma_x64_vop_b`: the constants' own lemma, the others linear's `lemma_x64_vop`/`lemma_x64_vmask`/`lemma_x64_vfirst` of the state seen as the linear profile's, the last two through x86-BT2's renaming); the run with memory now holding the xmm registers through the vector map (`xvec_rel` in `xbm_pre`, the entry's vector registers in `xentry_b`), the loads reading one supplied value per instruction (`xvals_b`: the pair's two 16-byte halves of `mem.vk`), the backward loop branch allowed by `x64_code_bt`'s targets; the load bounds in `xaccess_ok` (the 16 units inside the window from the certificate's `x2 + 16 <= len`, the constants inside the class map's 320 bytes); the operand clause from the emitter's profile and kinds (`lemma_nbt_x64_vec_bt`) and its converse (`lemma_x64_vec_bt_nbt`); one `vscan_b` loop placed against hand-written bytes (`xemit::tests::places_a_vector_skip_loop`) |
| x86-BT5 | end to end: `op::x64::xbtn::lemma_x64_bt_native` and `lemma_x64_bt_kept` (JS3' and JS1's block clause over the x86-64 run, from x86-BT1's one-run form and `lemma_x64_abi_bm` at the return, with every access at its certified bound, `xat_ok`); `x64_code_bt` of the emitter's operations (`btemit::emit` ensures `x64_bt_ops`; `xvec_op_bt` also admits a range test's lone words, which `check::wf_bt` admits and no emitter builds); JS7 over the bytes (`templates::xlowered_bt`, `lemma_x64_js7_bt`); the verified emitter (`btemit::encode_x64`, `xemit::emit_x64_bt`, `x64_bt_program_code`); `BtEncoded::x64_bytes`, `BtMap`'s `x64`, `exec::callable_bt`, `pages_call_bt`'s `xbt_ran` (S-jit-3-x64's backtracking cases); the linear load bounds folded into `lemma_x64_native` and `_find` (`xload::xload_at`); the x86-64 bytes run in the computed model against the VM (`bttests::the_bt_x64_*`), placed against hand-written bytes and the corpus (`places_small_bt_programs`, `places_the_bt_corpus`), and on amd64 in test/amd64's default build (`exec::bt_tests`, `jit::bt_calls_answer_as_no_jit`) |
| x86 default | `x86-jit` in the C API's default features, so every default amd64 build and CI leg maps x86-64 code; the build without it (`--no-default-features --features jit`) kept, tested and linted on amd64 by the `x86jit` check |
| VS-R-c, `\R` in `vm_run_cs` | `spec::vm_run_cs` takes `vm_run_cv`'s `AnyNewline` arm (JIT-NL-cs): on at `nl_next`'s end, else `vm_back_cs`, for a step's fuel; `lemma_run_cs` and `lemma_run_cs_nv` take the case, so the `cs` family's premise is `no_xg`, or the plainer run answering, without `no_nl` (this supersedes the VS-R row's `cs` premise); `lemma_run_cs_c`, `lemma_back_cs_c` and `lemma_rep_cs_c` ask for `no_nl`, as `vm_run_c` has no `\R` arm, and their native callers have it from `inst_ok`. Spec and proof only; no census program moves until BT-R |
| BT-look1-un | a one-step UTF lookbehind whose body `spec::look1_utf_body` does not admit, within `btlookn::LOOKN_MAX` (32) units, in native code (JIT1-bt-look1-un): under the bail class its guard tests every unit from `pos - len` to before the position (`btlookn::wguard_insns`, `btsim::look_at_insns`' `w`) and bails at one at or above 0x80, so the VM's walk back lands `len` units back (`btlookn::lemma_look1_wide_ascii`, `btutf::look_reads`); JS3' (`btlookn::lemma_behind_wide`), JS1 and JS2 (`lemma_wguard_cert`), the flags rule (`lemma_wguard_flags`), JS7 (`lemma_wguard_lowered`), x86-64 through the same operations; no new form, operand or checker fact, and the bodies `look1_utf_body` admits keep the one-unit guard's words. A true match bails (its units are wide). testinput4's 2 `Look1` programs move to native code. Not yet: zero-length and group lookbehinds in UTF mode |
| BT-R, a lone `\R` | native code for a lone `\R` (`AnyNewline`) outside UTF mode (JIT1-bt-nl): the template (`btnl`: the bound, the unit, CR then LF and, under `BSR_UNICODE`, VT, FF and NEL; a CR steps one unit more where an LF follows in the window; anything else backtracks), its run equation against `nl_end` (JS3'), certificate (JS1, JS2), flags rule and JS7 (`templates::cmp_const` gains LF, VT, FF, CR and NEL); no new form, operand or checker fact. The route: `bt_scan` takes it outside UTF mode and beside no recursion, a `\R` program is laid out as a verb program (`vm::spec_nl::plain_nl`, `vm/spec_nl.rs::nl_free`), so `native_attempt`'s `vm_run_cv` path answers; `utf_looks` refuses it. Moves testinput2's `^\R`; the plain layout's first-unit skip is lost for such programs, which ran on the VM before |
| VS-prop | a lone `\p{..}` or `\P{..}` (`Prop`) and its `RepeatOne` in the state model (VS4r-prop): `spec_prop::prop_local` (a property that converts, `unicode::operand_ok`) is a `spec::local_item`, and `char_ok`'s arm is `spec_prop::prop_char` (`verify::prop_spec`), so `specified_cv` admits it lone and repeated (`rep_local`); `unicode::step`'s `prop_stepped` (no error, on or back as `local_item_spec` says) through `lemma_prop_stepped`; a one-step lookaround does not take one (`look1_at`), and native code refuses it (`bt_scan`, BT-prop), so `bt_census` is unchanged; `prop_census`: 166 of the 186 programs with a property admitted; `recurse_census` 132 of 160 admitted, which supersedes the VS-recurse-b rows' 130 (the 2 more hold a property) |
| BT-reflist-i | a caseless duplicate-name reference (`BackrefList { caseless: true }`, `(?Ji)...\k<N>`, upstream's `OP_DNREFI`) outside UTF and UCP mode in native code (JIT1-bt-reflist-i): `btsim::inst_ok` admits it under `fold_ok`, as BT-ref-i's caseless `Backref`; the template (`btreflisti::reflisti_insns`, opaque) is BT-reflist's group tests (`rsel_insns`), whose set exit enters the last group's caseless backreference template (`refi_insns`) past its two loads, then that template; JS3' against `spec::ref_first_c` and `refi_end_c` (`btreflisti::lemma_refi_from`, `lemma_reflisti`, `lemma_body_reflisti`), JS1 and JS2 (`lemma_reflisti_cert`, `reflisti_f`), the flags rule (`lemma_reflisti_flags`), JS7 (`lemma_reflisti_lowered`), x86-64 through the same operations; no new form, operand or checker fact. The route: `bt_scan` takes it outside UTF and UCP mode (`spec::refi_inst`); `utf_looks` already refuses it in UTF mode. Moves no corpus program (the corpora have none) |
| BT-prop | a lone `\p{..}` or `\P{..}` and its `RepeatOne` in native code, in either mode (JIT1-bt-prop): a property that converts is a local item layer 1 encodes, tested one unit through the class map as a class is (`btsim::item_ok`'s arm `btprop::prop_item`, which is `spec_prop::prop_local`; `unit_ok`'s `spec_prop::prop_char` of the unit; the builders `btprop::prop_item_x` and `prop_unit_x` over the VM's `unicode::operand_known` and `prop_holds`); in UTF mode the units at or above 0x80 are the bail class's and the read-set bridge over `local_item` already covers it (statement 20's view, its `Prop` arm, as the class map); no new template, form, operand or checker fact. The route: `bt_scan` takes it where its operand converts (`btprop::prop_scan_x`), and `any_no_unit_x` leaves every UTF program with a property to the VM (`btprop::prop_item_x`: a bail at a wide character reruns the attempt, BT-nounit's cost, until a wide template). testinput4 10 native and 63 refused to 14 and 57, testinput5 14 and 49 to 17 and 45 |
| VS-cset | a caseless set (`CaselessSet`, `(?i)k` and `(?i)s` in UTF or UCP mode) and its `RepeatOne` in the state model (JIT-UTF-cset): a `spec::local_item`, and `char_ok`'s arm is `spec_cset::cset_char` (the program's set holds the character), so `specified_cv` admits it lone and repeated; `unicode::step`'s `cset_stepped` through `lemma_cset_stepped`; `prov::item_from` takes the program's sets for its arm (`spec_cset::cset_from`); a one-step lookaround does not take one (`look1_at`), and native code refuses it (`bt_scan`; BT-wide slice 2), so `bt_census` is unchanged; `cset_census`: 71 of the 71 programs with a caseless set admitted |
| BT-rec-shared | a call target two groups share, `(?R)` and the group whose capture starts at instruction 0, in native code (JIT1-bt-rec-shared): `levels::chain_moves`' call rule is `levels::call_in` (the target's chain holds the group's node with no opener after its last one, which is what `lemma_lv_call` reads) in place of the node last, checked by `btchain::call_in_x` in `moves_x`; `chain_build` keeps every group calling a target and enters it with each node it lacks, the outer's first (`ch[0] = [-2, -3]`); the census mirror follows. No template, form, operand, checker fact, state model or VM change. testinput2's two `((abc (?(R) (?(R1)1) (?(R2)2) X \| (?1) (?2) (?R) )))` forms move to native code (160 native and 99 refused to 162 and 97); golden.txt unchanged |
| BT-R-rep, a repeated `\R` | native code for a greedy or possessive `RepeatOne` over `\R` (`AnyNewline`) outside UTF mode, its minimum at most its maximum (JIT-NL2): the body (`btnlrep::nlrep_insns`: the minimum's run of the lone `btnl` template to the backtrack routine, the floor in x14, the run of the counts past it, a greedy repeat's frame) and the resume (`nlrep_res_insns`: one unit back, and the CR of a CR LF too, `nlrep::give_back_n`), their run (JS3') against `nrep_start` and `nrep_back`, certificate (JS1, JS2), flags rule and JS7; no new form, operand or checker fact. The dispatch: `btsim::body_insns`, `resume_insns` and `inst_ok` (`btnlrep::nlrep_ok`: no bail class, the data words the minimum and `rep_data`'s `Lazy` figure of the counts past it, which `btvalidate::plan` lays out) take the repeat, `btnlrep::lemma_nlrep_code` proves the run's premise from `bt_code`, and `btrep::lemma_rep_head` and `lemma_reps_sim` call its run. The route: `bt_scan` takes it outside UTF mode (`btnlrep::nlrep_scan_x`, `nlrep::nl_rep_ok`); a lazy one stays on the VM. Moves testinput2's 5 `RepeatOne<AnyNewline>` programs |
| VS-lbu | zero-length lookbehinds in UTF mode in the state model (VS4s-lbu): `spec::look_g_at`'s `Behind` arm is `min == max && (!utf || spec_lbu::behind_ok(prog, max))`, `behind_ok` (opaque) `!utf || max == 0`, so `(?<!^)ETA` is a group lookaround in UTF mode; `assert::look_behind`'s VS-group clause holds under it (`spec_lbu::lemma_back_zero`: the UTF walk back of no characters stays put), so `exec_inner`'s clauses cover those programs. Proof and spec only; `bt_census` counts `(?<!^)ETA` under `encoder` rather than `Look` (testinput5 `Look` 2 to 1) until BT-lbu-a gives it native code |
| BT-lbu-a | group lookarounds in UTF mode in native code, lookaheads and zero-length lookbehinds, in a program of the plain route (JIT1-bt-lbu): `btsim::group_ok` takes the bail class beside a lookaround in a layout with no verbs (`btvalidate::group_ok_x`); the read set steps through a group (`btutf::reads_grp`, `reads_back`'s lookaround-mark arm), and the bridge over it (`btutfg::anchors_okg`: a `LookStart` is `look1_utf_at` or `look_g_at` in the UTF program itself, so its group steps are `nonutf(p)`'s, `btutfg::lemma_group_same`) and the cut (`btcut::lemma_grp_cut`) carry the run through them; `btgroup`'s lemmas keep the reads (`way_reads`); no new template, form, operand or checker fact. The route: `vm::bt::utf_looks` admits a `look_g_at` lookaround in a `plain_nl` program; the route with verbs keeps `btutf::anchors_okl`. testinput5 17 native and 45 refused to 18 and 44 (`(?<!^)ETA`); golden.txt one line added. Not yet: lookbehind groups of a length (BT-lbu slice C), atomic groups in UTF mode |
| VS-lbu-c | UTF lookbehinds of one length above zero in the state model (VS4s-lbu-c): `spec_lbu::behind_ok` is `!utf || max <= btlookn::LOOKN_MAX`, and `group_step`'s arm for them is `spec_lbu::behind_u`, the VM's walk back of `max` characters (`spec::back_from`), whose machine side is `spec_lbu::look_u_started` in `assert::look_g_started`, established by `look_behind`, `split::behind_open` and `split::behind_short`; the witness bridge and the run's turn take it. Proof and spec only; native code refuses them (`spec_lbu::behind_long` in `btutfg::anchors_okg` and `vm::bt::utf_looks`) until BT-lbu-c (the next row, in the same pull request), which deletes `behind_long`. `bt_census` at this step: testinput4 `Look` 8 to 3, `encoder` 0 to 5 (`(?<=(.))X` among them), routes unchanged; `prop_census` admits 168 of 186 (was 166) |
| BT-lbu-c | UTF lookbehind groups of one length above zero in native code (JIT1-bt-lbu-c): with the bail class, `btsim::group_insns`' lookbehind start puts BT-look1-un's wide guard (`btlookn::wguard_insns`, through the opaque `btsim::gwide_insns`) between its check and its push, so a unit at or above 0x80 among the `max` walked back bails; the read set keeps those units (`btutfg::grp_back` in `btutf::reads_grp`), so that `btutfg::lemma_group_same` holds for the walk back by characters (`spec_lbu::lemma_behind_u_ascii`, `lemma_behind_u_short`); `group_ok` caps such a length at `LOOKN_MAX`; `anchors_okg` and `vm::bt::utf_looks` take them. `bt_census`: testinput4 18 native, 53 refused (was 16, 55), `encoder` 5 to 0 (`(?<=(.))X` native), `nounit-utf` 11 to 14; `golden.txt` +5 lines |
| BT-atomic-u | atomic groups (and possessive group repeats) in UTF mode in native code, in a program of the plain route (JIT1-bt-atomic-u): `vm::bt::utf_looks` admits `AtomicStart`/`AtomicEnd` in a `plain_nl` program and `utf_unlooked` refuses them (no bail class, no read-set bridge; `btvalidate::utf_unlooked_x`); `btutfg::anchors_okg` drops its no-atomic conjuncts; `btsim::group_ok` takes the bail class beside any group in a layout with no verbs (one checker-spec conjunct, `btvalidate::group_ok_x`); the read set steps through an atomic group's start and end (`btutf::reads_ascii` to `reads_grp`) and pops its mark (`reads_back`), and `btutf::lemma_run_view`, `lemma_back_view_cv`, `btutf_rec::lemma_back_view_cvr` and `btcut::lemma_run_cut` carry the run through them (`btutfg::lemma_group_same`'s atomic arms, unchanged); `btnative::lemma_head_step`'s atomic arm takes the bail class. No template, form, operand or `vm/spec.rs` change. `bt_census`: testinput1, 2, 4 and 5 unchanged (testinput5's `(Y)X\1{2,4}+b` has an empty-iteration check, off the plain route); testinput1 and 2 recompiled with UTF: native 327 to 394, with memo points 13 to 39, refused 466 to 399; golden.txt unchanged. Atomic groups beside verbs, conditions, counted groups or recursion stay on the VM |
| BT-atomic-u-cv | atomic groups in UTF mode in native code beside conditions on the capture state, counted groups' tests and empty-iteration checks, with no recursion (JIT1-bt-atomic-u-cv): `vm::bt::utf_looks` admits `AtomicStart`/`AtomicEnd` in a program with no recursion's instruction (`vm::bt::no_rec_x`); `btsim::group_ok` takes the bail class beside verbs for an atomic group (one checker-spec conjunct, `btvalidate::group_ok_x`); `btutf::cv_okl` asks `anchors_okc` (no lookaround group, atomic groups admitted) and `lemma_run_view_cv` steps an atomic group through `lemma_grp_view_cv` (`btutfg::lemma_group_same`, unchanged); the cv bridge lemmas take `spec_napl::no_closed` of the stack, so that where an `AtomicEnd` is `Stuck` the rest of `vm_run_cv`'s fall-through is too (`btutf::lemma_cv_stuck`); `lemma_back_view_cv` drops a recursion's mark itself; `lemma_cv_ends`' stacks admit atomic marks; `btcall` takes `cv_okr(p) || cv_okl(p)`. No template, form, operand, layout code or `vm/spec.rs` change. `bt_census` (base a1006bb0): testinput5 34 native and 28 refused to 36 and 26 (`(Y)X\1{2,4}+b`, `(\x{123})X\1{2,4}+b`); testinput1, 2 and 4 unchanged; testinput1 and 2 recompiled with UTF: native 394 to 412, with memo points 39 to 48, refused 399 to 381; golden.txt +2 lines (the two testinput5 programs). Atomic groups beside verbs, `(*ACCEPT)`, recursion or a lookaround group stay on the VM in UTF mode |
| BT-condR-u | the recursion conditions (`(?(R)`, `(?(Rn)`, `(?(R&name)`) beside recursion in UTF mode in native code, with the bail class (JIT1-bt-u-rec, "Recursion conditions in UTF mode"): `btsim::condr_ok` no longer refuses the bail class (`btcondr::condr_ok_x`), and `btcondr::lemma_condr_step` states where it goes, so `btcond::lemma_body_cond` keeps the read set (`way_reads`); `btutf::reads_ascii`'s `Cond` arm follows `spec::cond_next_r` (the stack's innermost open call) where it followed `cond_next_c`, and `lemma_reads_cnt` states it; `btutf_rec::cv_okr` drops "a recursion condition only with no recursion" and `lemma_run_view_cvr`'s condition arm takes the same branch in either mode (`btutf_rec::lemma_cond_next_r_mode`: `rec_open`, `rec_group_c`, the lists and `no_recurse` read no mode); `vm::bt::utf_looks`, `utf_looks_x` and `bt_scan` stop refusing `spec::cond_r_inst` in UTF mode. No template, form, operand, certificate or `vm/spec.rs` change. `bt_census` (base b60566f7): testinput1, 2, 4 and 5 unchanged; testinput1 and 2 recompiled with UTF: native 412 to 420, refused 381 to 373 (the `Cond` row's 12 go: 8 to native code, 4 to `Recurse+cut`, which keeps them outside UTF mode too); golden.txt unchanged. Verbs and `(*ACCEPT)` beside recursion, and a recursion condition inside a lookaround or an atomic group beside recursion, stay on the VM in UTF mode |
| BT-verbs-u | unnamed verbs in UTF mode in native code where no verb has a boundary, first slice (JIT1-bt-verbs-u): `btutf::verbs_u` (every `Verb` an unnamed `(*COMMIT)`, `(*PRUNE)`, `(*SKIP)` or `(*THEN)` with no `ThenBranch`/`ThenGroupEnd` marker, only one-step lookarounds, no recursion), checked by `vm::bt::verbs_u_x`; `vm::bt::utf_looks` and `bt_scan` admit such verbs in UTF mode; `btsim::bail_nv` is `no_accept && (no_verb \|\| verbs_u)` (`btvalidate` mirrors it); no verb of such a program has a boundary (`btutf::lemma_vb_none`, retired by BT-look-cond-u S3, where every cut is guarded by `btutf_ctx::cut_static`), so a cutting verb's backtrack ends the attempt alike in both modes; the read set's verb arms (`reads_ascii`, `reads_back`, and the cut theorem's, `btcut`), the cv bridge's verb step (`lemma_verb_view_cv`) and backtrack, the templates' reads with the bail class (`btutf::lemma_reads_verb`, `lemma_reads_vback`), `btnative::ends_within` with the read set, and `btcall::lemma_verb_answers_u` answering a verb's outcome through `lemma_attempt_cv`. No template, form, operand, layout code or `vm/spec.rs` change. `bt_census` (base 14da6d7a): testinput1, 2, 4 and 5 unchanged; testinput1 and 2 recompiled with UTF: native 412 to 458, refused 381 to 335 (46 programs, among them `a+b?(*SKIP)c+(*FAIL)`, `(\w+)b(*COMMIT)\w{2}`, `aaaaa(*COMMIT)(*SKIP)b\|a+c`, `.*?a(*SKIP)b`, `(?>a(*COMMIT)b)c\|abd`, `^.*? (a(*THEN)b)++ c`); golden.txt unchanged. A verb with a boundary (a `(*THEN)` inside an alternation, a verb inside a lookaround group), a verb beside recursion, `(*ACCEPT)`, marks and named verbs stay on the VM in UTF mode |
| BT-verbs-u S2 | a `(*THEN)` inside an alternation in UTF mode in native code (JIT1-bt-verbs-u, S2a to S2c): the read-set bridge over `vm_run_cv` carries the verbs' contexts under every context map (`btutf_ctx::ctx_all`, `ctx_back`; S2a), the read set's `(*THEN)` cut is guarded by the agreement of its static and dynamic boundary (`btutf_ctx::then_static`, since BT-look-cond-u S3, `cut_static` for every cutting verb; the producer `btutf::lemma_reads_vback` at the layout's map, the consumer `lemma_verb_back_cv` through `lemma_ca_then` (S3: `lemma_ca_cut`), `btverb::lemma_verb_resume` naming its landing; S2b), and `btutf::verbs_u` admits the `ThenBranch` and `ThenGroupEnd` markers (`vm::bt::verbs_u_x`; `lemma_vb_none` for the scans without `then`, retired by S3; S2c). No template, form, operand, layout code, exec path or `vm/spec.rs` change. `bt_census` (base e7a9bac0): testinput1, 2, 4 and 5 unchanged; testinput1 and 2 recompiled with UTF: native 466 to 507, refused 327 to 286 (41 programs, among them `^(aaa(*THEN)\w{6}\|bbb(*THEN)\w{5}\|ccc(*THEN)\w{4}\|\w{3})`, `^.*? (a(*THEN)b\|(*F)) c`, `aaaaa(*THEN)(*PRUNE)b\|a+c`, `^((abc\|abcx)(*THEN)y\|abcd)`); golden.txt unchanged. A `(*THEN)` alternation beside a lookaround group, an assertion condition or recursion, `(*ACCEPT)`, marks and named verbs stay on the VM in UTF mode |
| BT-recurse-loop | the recursion loop search's false alarms (JIT1-bt-recurse-loop), route only: `btchain::zero_moves` drops a call's arc over itself (R3: a call comes back only through its group's `GroupEnd`, whose second-phase arcs reach the instruction after every call into the group, or an `(*ACCEPT)`, whose second-phase arcs now reach the instruction after every call), and in the first phase a `GroupEnd` of the call's own group ends the path while another group's goes on inline only (R2: `vm::recurse::group_end` returns only from the innermost recursion). A firing call runs inside the innermost call into its group, whose entry the path to it never leaves, so the search still reaches it (`rec_loop_free`'s doc). 4 of the 9 testinput programs `rec_loop_free` refused pass; the 5 real loops stay refused. testinput1's L1/L2 program moves to native code (421 native and 72 refused to 422 and 71, `Recurse+cut` 13 to 11); its RFC 2822 mailbox pattern now stays on the VM through `many_pushed_vars_x` (`pushvars` +1), `(a\|)*(?1)b` through `rec_end_once` and testinput2's `((?2){0,1999}())?` through `end_reentry_free`. No template, form, theorem, state model or VM change; golden.txt unchanged |
| BT-memo | memo-planned programs take native attempts (JIT1-bt-memo): `vm::bt::make` no longer refuses memo points, nor `native_attempt`; `exec::attempt_warm` and `attempt_memo`'s `Status::Warm` arm call `vm::bt::native_memo` after the attempt's match call and before `memo_run`, its answer ending the attempt through `warm_end`, its contract framing the memo table, its session and the class runs; `memo_cap` caps the credit of the driver call's first attempt at 1,000 + 16 x size and of every later one at 16 x size (`memo_grant`), neither growing with the subject, and a generic bail under that cap turns the call's native attempts off; both native searches and the lean entry still refuse the programs. No template, form, operand, seam or checker fact changes |
| BT-callout-nop | callout points (`Callout`, `(?C1)`, string callouts, `PCRE2_AUTO_CALLOUT`) outside UTF mode in native code, with no callout function (JIT1-bt-callout): `spec::vm_run_cs` takes `vm_run_cv`'s callout arm (on at the same position for a step's fuel; `lemma_run_cs` and `lemma_run_cs_nv` take it, `lemma_run_cs_c`, `lemma_back_cs_c` and `lemma_rep_cs_c` ask for `no_co`); the template is empty, a control item's as a `Jump` to the next instruction's (`btsim::ctl_insns`), and a callout point is not `straight`, so the next head charges; `btsim::inst_ok` asks for something past it, the verbs layout and no bail class. The route: `vm::spec_nl::plain_nl` gains `co_free`, so a callout program is laid out with verbs and takes the driver's attempts; `bt_scan` takes it outside UTF mode where its number is in range (`vm::bt::co_pre`), beside no recursion, and no longer ensures `no_co_hidden`; `utf_looks` refuses it. With a callout function and callout points the call runs the matcher (JS8, 3.7). testinput2 173 native and 86 refused to 190 and 69 (17 callout programs; the 2 beside recursion stay); golden.txt gains 19 `bt` lines |
| BT-vars-calls | many-variable programs whose pushes ride on calls (JIT1-bt-vars, the route), route only: past `vm::bt::PUSH_VARS` (48) and up to `vm::bt::CALL_VARS` (128) variables and `CALL_SCAN` (0x1000) instructions, `vm::bt::many_pushed_vars_x` keeps a program's code when it has no greedy or lazy single-item repeat, no pusher the VM pays a flat frame or nothing for reachable from instruction 0 without a call (`top_pushes_x`; a called group's end only with a call after it through writes, `call_next_x`) and no loop without a call (`call_free_loop_x`, Kahn's order over the level graph), since the VM's `Recurse` copies every variable into its call record as a native push does. testinput1's RFC 2822 mailbox pattern (466 native and 26 refused to 467 and 25, -75% over its subjects) and testinput5's 41-group recursion (21 and 41 to 22 and 40) move to native code. No template, form, theorem, state model or VM change; golden.txt unchanged |
| BT-napl | non-atomic positive lookarounds (`(*napla:`, `(?*`, `(*naplb:`, `(?<*`, `spec_napl::look_n_at`) in native code (JIT-LOOK-napl-bt), over VS-napl's state model and VS-napl-cs's `spec::vm_run_cs` step: the layout's flag `BtLay::napl`, set for a `spec_napl::napl_prog` program outside UTF mode (`btnapl::napl_x`, `wt_prog_x`), and with it clear every frame and template reads as before; a non-atomic mark is a group mark and the closed marker a frame of the closed site `c0 - 1` (`btnapl::closed_site`) whose third word counts its span; templates `btnapl::scan_n_insns` (`spec_napl::top_open`'s search, a closed span skipped whole), `aend_insns`, `lend_insns` (the frames above the mark pushed back, the closed frame pushed), `start_insns` (a charge for `napl_cost`'s second call, then the group start) and `closed_res_insns`; JS1/JS2, the flags rule, JS7 and JS3' (`btnapl::lemma_napl_step`, `lemma_napl_resume`); x86-64 through the same operations. `bt_scan` admits a `look_n_at` start in a `napl_prog` program. `btscope::ctx_of` builds a context map for such a program, as `bt_covered` does. 7 census programs move to native code |
| BT-napl-verb | verbs beside a non-atomic lookaround in native code (JIT-LOOK-napl-bt, "BT-napl-verb"): `spec_napl::napl_prog` asks `spec::rv_verbs` in place of no verb (`btnapl::napl_verbs_x` in `bt_scan` and `layout_base`); such a verb has no boundary (`spec_napl::lemma_napl_boundary`), and `verbs::verb_frames` names the non-atomic lookarounds' frames. testinput2 6199 moves to native code |
| BT-napl-g | positive group lookarounds beside a non-atomic lookaround in native code (JIT-LOOK-naplg): `spec_napl::napl_prog` asks `spec_napl::pos_look_g` (every `spec::look_g_at` lookaround positive) in place of `no_look_g` (`btnapl::napl_x`); in a layout with BT-napl's flag such a lookaround's `LookEnd` gets `btnaplg::gend_insns` (BT-napl's scan, which pops a closed span whole, its site checks, then the cut at its own mark and on at the mark's position), as `spec_napl::napl_step`'s `look_g_at` branch and `spec::group_step` say; JS1/JS2, the flags rule, JS7 and JS3' (`btnaplg::lemma_gend_step`); x86-64 through the same operations. A negative group lookaround beside one stays on the VM. testinput2 6281 and 6284 move to native code |
| BT-napl-accept | an unnamed `(*ACCEPT)` inside a non-atomic lookaround in native code (JIT-LOOK-napl-acc, items 9 to 13), over VS-napl-acc's state model (`spec_napl::acc_n`, `accept_n`): no new template; in a layout with BT-napl's flag, `btsim::accept_insns`' scan for the lookaround's mark is bounded by the closed site in place of `l.l0` (`btnapla::acc_t`), so a closed frame above the mark, where `spec::accept_step`'s `top_mark` is `Stuck`, bails at the site check (`btnapla::lemma_site_a`), and at the mark the code goes on as for a positive group lookaround (`btnapla::lemma_acc_look_pos`); `btsim::accept_ok` takes a `look_n_at` encloser (`btnapla::acc_look_ok`); `bt_scan` and `layout_base` admit a flagged program whose every `(*ACCEPT)` is `spec_napl::acc_n_at`'s (`btnapla::acc_n_x`). An atomic group's mark above the lookaround's bails (conservative). testinput2 6193 and 6196 move to native code; golden.txt +2 |
| BT-vlb | variable-length lookbehinds outside UTF mode (`spec_vlb::look_v_at`, `(?<=\d{2,3}\|ABC)`) in native code (JIT-LOOK-vlb-bt), over VS-vlb's state model (`spec_vlb::vlb_step`, `retry_step`): the mark a lookaround mark; the retry choice point a frame of the retry site, an ordinary site of the `LookEnd`'s (`btvlb::retry_sites`, `retry_enc`), its third word the last start; templates `btvlb::vstart_insns` (the walk's end clamped to the floor, the mark and the retry pushed), `vend_insns` (the scan pops to the mark; ended elsewhere, every frame is pushed back) and `vres_insns` (the retry's resume, one character on); a layout with them has `v_ok` (no closed marker, `spec::rv_verbs`); JS1/JS2, the flags rule, JS7 and JS3' (`btvlb::lemma_vstart_step`, `lemma_vend_step`, `lemma_back_retry`); x86-64 through the same operations. `bt_scan` admits a `look_v_at` start in a `spec_vlb::vlb_prog` program. testinput2 198 + 6 native / 61 refused to 201 + 6 / 58 |
| BT-scs | `(*scan_substring:(list)...)` (`spec_scs::scs_at`) outside UTF mode in native code, first cut (JIT-LOOK-scs-bt), over VS-scs's state model and BT-send's writable subject end (x1 the current end, x12 the whole length): the layout's flag `BtLay::scs` (`BtLayout.scs`), set by `btvalidate::layout_base` for a program `btscs::scs_x` admits (a `spec_scs::scs_prog` one whose every instruction is `btscs::scs_inst`'s: no caseless backreference, reference to a duplicated name, group, verb but an unnamed `(*COMMIT)`, `(*PRUNE)` or `(*SKIP)`, or other lookaround in it; case-sensitive backreferences since BT-scs-ref; anchors and word boundaries, inside the body or out, their templates' x1 kept to the landing and the block's `NOTEOL` the view's in a scanned group too, `btrun::call_words`; conditions on the capture state, counted groups' tests and their increments, their templates' x1 kept to the landing, `btcond`, `btcount`; one-step lookaheads in a body, `spec_scs::look1_ahead` and `assert::look1_on` saying the VM decides one in its step over the cut subject, their template's x1 kept to the landing through `btlook::creach`; one-step lookbehinds in a body, but one with the wide guard (`btlookn::look1_wide`), `assert::look_start_step` deciding one in its step in a scanned group too over the units before the position, which the cut keeps, `spec_scs::scs_prog` no longer asking `look1_ahead`, the template's floor check and guard x1 kept, `btlook::lemma_look_floor`, `lemma_look_guard`; an unnamed `(*COMMIT)`, `(*PRUNE)` or `(*SKIP)` in a body or beside it, `spec_scs::scs_prog` asking `spec::rv_verbs` so that backtracking onto one ends the attempt, `spec_scs::lemma_scs_boundary`, `verbs::verb_frames` naming a scan_substring's frames, the template and its resume x1 kept, `btverb`, `btscs::lemma_scs_back_verb`; a positive group lookaround in a body, around one or beside it, `spec_scs::scs_prog` asking `spec_napl::pos_look_g` and a group's `LookEnd` a `spec_scs::g_end` that `exec::scs_end_inst` leaves to the general arm, its start BT-group's template with x1 kept, its end `btnaplg::gend_insns` (`btscs::own_s` asking a scan_substring's data word), `btscs::lemma_scs_head_gend`, its mark resumed through `btgroup::lemma_mark_resume`) without the bail class, with BT-napl's flag for the closed spans and the restore site `c0 - 2` (`btscs::restore_site`, a frame whose third word is the end it puts back); `btsim::bt_code_u`'s `l.napl ==> (l.scs \|\| napl_prog(p))`; templates `btscs::sstart_insns` and `send_insns`, the x12 stub and the next start's guard `cmp x12, x1`; JS1/JS2, the flags rule, JS7 and JS3' (`btscs::lemma_sstart_step`, `lemma_send_step`, `lemma_bt_entry_x12`). The C side's premise (`btcall::scs_call`): the code answers with `PCRE2_NOTEOL` off, and `vm::bt::attempt_in` runs the VM for the other attempts (JS8). `bt_scan` admits a scan_substring's start in a `scs_prog` program (`btscs::scs_prog_x`). testinput2 201 + 6 native / 58 refused to 206 + 6 / 53, then 210 + 6 / 49 with anchors, then 212 + 6 / 47 with conditions and counted groups, then 213 + 6 / 46 with one-step lookaheads, then 218 + 6 / 41 (after BT-scs-ref) to 222 + 6 / 37 with verbs, then 224 + 6 / 35 to 225 + 6 / 34 with one-step lookbehinds, then 229 + 6 / 30 with positive group lookarounds |
| BT-scs-ref | case-sensitive backreferences in and after a scan_substring body in native code (JIT1-bt-scs-ref): in a layout with BT-scs's flag the template first tests its slots for an unset group (`add x11, xN, #1; cbz x11`, the `PCRE2_MATCH_UNSET_BACKREF` form's words, `btsim::ref_u`), which backtracks (or goes on under that option, `btsim::ref_ut`), and its end check `cmp x14, x1; b.hi` goes to the bail exit instead of the backtrack routine (`btsim::ref_x`, `btvalidate::ref_b`; the same forms and facts, 4 words more without the option), so a reference to a set group that ends past the scanned group's end bails at that view and the VM answers (JS8), one to an unset group fails at every view as the VM fails it, and one within the view compares the window, which is the whole subject's text there (`btnative::prefix_of`); `btref`'s lemmas keep x1 to their landing (`btscs::x1_kept`) and `lemma_body_ref` runs at any view under the flag; `btscs::x1_tmpl` and `scs_inst_x` admit a `Backref` without `caseless` (`lemma_nf8_ref`). testinput2 213 + 6 native / 46 refused to 217 + 6 / 42 |
| BT-wide, the template (W-a) | `Inst::LiteralAlt { first, count }`, the native view's item for a wide caseless one, in the state model and in native code (JIT-UTF-wide): `spec_lalt::lalt_spec` (the first of its literals there, the same in either mode; no `spec::local_item`, as the VM fails on it) is the arm of `vm_run_c`, `vm_run_cs`, `vm_run_cv` and `btutf::reads_ascii`, and the relation lemmas between the runs take it; `spec_lalt::lemma_wide_item` is the bridge (in UTF mode an item whose members are scalars steps as the `LiteralAlt` over their UTF-8 encodings, on any subject: `lemma_enc_read`, `lemma_read_enc`, the unchecked form a surrogate). The template (`btwide::lalt_insns`, 9n + 1 words a member of n units, at most 149): the cursor x15 = x2 + j bounded, loaded and compared with the member's unit, to the next member at the first that differs, then the position on unit by unit; no class map, no bail, no new form, operand or checker fact; JS3' (`lemma_lalt_run`, `lemma_body_lalt` over `vm_run_cs`), JS1 and JS2 (`lalt_f`, `lemma_lalt_cert`), the flags rule, the builder, and JS7 with one new disjunct, `templates::wide_unit` (a `cmp w9` immediate from 0x80 to 0xFF, a member's unit; layer 1 takes a `LiteralAlt` only when every unit is at or above 0x80, `btwide::lalt_units_ok`). The view's run (`spec_wview::lemma_wview_run`): in UTF mode the state model's run of the view (`wview_of`: wide items as `LiteralAlt`s, no repeat's item, no one-step body, no backreference yet) is the program's, on any subject. No program moves: `btutf::ref_ok_u` (and so `utf_looks`, `anchors_okl`, `anchors_ok`) refuses a `LiteralAlt` until the route (the view's builder, `BtPlan::emit` from it, the lazy search's cut over it) takes it; `bt_scan` takes a lone `CaselessSet`, which the emitter still refuses. `bt_census` unchanged (421, 160, 14, 17 native); golden.txt unchanged |
| BT-wide, the route (option b) | A UTF program with a wide caseless item, compiled **without** `PCRE2_MATCH_INVALID_UTF`, gets code built from its wide view's copy (JIT-UTF-wide statements 10, 11): `btwide::wview_copy` builds the view as a program of its own (every field but the instructions and literals copied by views, `spec_wview::same_parts`; `wcopy`), `spec_wview::lemma_wcopy_run` gives its run equal to the program's; `vm::bt::make` takes it (`btwide::wview_route`: plain, no group, lookaround or backreference) through `BtPlan::emit_view`, whose plan keeps the program it answers for (`src`, `btcall::plan_view`), and `btcall::lemma_wcopy_searched` gives that program's `bt_searched` from the copy's. The lazy `MATCH_INVALID_UTF` cut is now asked only of programs with the option (`btutf::lazy_cut`; `bt_searched`, `vm::bt::native_search`, `vm::exec::exec_range`, `driver`'s `ranged`), and `driver::VmAttempt`'s invariant proves a lazy search runs only under it: a `LiteralAlt` compares units at or above 0x80, which the cut's premise (a unit at or above 0x80 at the fragment's end) does not take. So **a wide program compiled with `MATCH_INVALID_UTF` stays as before**: its own code, which bails at each wide character, or the VM where some item no unit passes. `btemit` takes `btwide::wf_ranges_w` (sizes, side tables, the last instruction's targets and no fall past the end, not `verify::inst_ok`, which refuses a `LiteralAlt`). `bt_census` unchanged (its wide programs have a caseless backreference) |
| BT-refu-wide | A caseless backreference in a wide view (JIT-UTF-refw): the view takes each caseless `Backref` outside a repeat's item or a one-step body to `Inst::BackrefWide { group, first, count }` (additive, mode-free: its state-model step is UTF mode's caseless walk, `spec_wview::refw_end_c`; the compiler never emits it, `verify` refuses it, the VM fails on it), with a table of keys (the group's wide characters the compare can meet, as literals after the view's). The template (`btrefw::refw_insns`): BT-ref-iU's head and loop, whose bail check sends a group unit at or above 0x80 to the wide block: per key, its units against the group's text, then a trie over its class's encodings (`wclass`: the character, its other case, its caseless set) against the subject; the position only moves forward. JS3' (`lemma_body_refw` through `lemma_refw_walk`, the bridge to `refu_walk(true, ..)`), JS1 and JS2 (`refw_f`, `lemma_body_refw_cert`), JS7 (`lemma_refw_body_lowered`, `wide_unit` immediates only), the flags rule and the builder (`refw_body_b` over `refw_table_x` and `keys_len_x`); `btsim::inst_ok`'s arm `refw_ok` reads no place (a table, the code's fit). `BackrefWide` is not `straight` (its loop ends the block). `btwide::wview_route` takes a `Backref`, but not in a view with a local item and a choice (`btwide::refw_bails_x`, a route: a wide item's near miss would take the local item to the same wide unit and bail, +17% to +156% per call against the VM for `(\x{10a}|a)b\1` and `(a\x{10a}b|ab)\1`), nor with a local item after a `BackrefWide` (every attempt reaching it at a wide unit bails: +32% for `(\x{2c65}\x{2c65})\1Y` on a long wide run), which keeps the VM as before; since BT-narrow, neither clause counts a narrow lone item. `bt_census` (now counting a program `vm::bt::make` takes through the view, `view_native`): testinput4 native 18 to 21, testinput5 22 to 32 (base d868dc25) (`(ΣΆΜΟΣ) \1`, `(σάμος) \1`, `(\x{10a})\1`, `(\x{23a}\x{23a}\x{23a})?\1` and the rest of `nounit-utf`'s 12 but the two `\1Y` programs). A program the route does not take (a counted repeat, `^(\x{00b5})\1{2}$`, or a condition, `(ΣΆΜΟΣ) \1*`: not `plain_nl`) stays on the VM |
| BT-narrow | Narrow lone items fail, not bail, at wide units in UTF code (JIT-UTF-narrow, statements 8 to 13, over VS-narrow's 1 to 7): a lone local item that no unit at or above 0x80 passes in either mode (`btnarrow::narrow`: an ASCII `Char`, an ASCII `CharCaseless` pair, a class of ASCII characters, a literal of ASCII units; UTF caseless `k`, `s`, `[k]`, `[sk]` are not) gets unit tests without the bail class's compare (`btsim::body_insns` passes `btnarrow::ibail` = `l.bail && !narrow`, closed, to `units_insns`; a repeat's item and `.`'s peek keep `l.bail`), two words fewer per test. JS3' (`btrun::lemma_units` with the flag: a unit of the bail class is in no set and fails `unit_ok`, `btrun::bail_fails`; `btnarrow::lemma_item_reads_n` gives `btutf::item_reads_n`'s new disjunct), JS1 and JS2 (`btcert::body_f`, `lemma_units` with the flag), JS7 (`btlowered`'s item arm, fewer words of the same forms), the flags rule, the builder (`btvalidate::tmpl_b`, `tmpl_len_x` through `ibail_x`) and the oracle encoder (`btenc::unit_test`). The route: `btwide::refw_bails_x` counts a local item only when it is not narrow or is a repeat's item, so `wview_route` takes `(\x{2c65}\x{2c65})\1Y`, `(\x{23a}\x{23a}\x{23a})\1Y` (testinput5 1321, 1324) and the near-miss rows `(a|\x{10a})b\1`, `(\x{10a}|a)b\1`, `(a\x{10a}b|ab)\1`; `a*(\x{10a})\1` and `(\x{23a})\1[sk]` keep the VM. `bt_census` (base 528db2b1): testinput4 21, testinput5 32 to 34. golden.txt: 159 programs' lines move (each UTF program with a narrow lone item) |
| BT-refu-wide-cv | The wide view beside counted groups and conditions on the capture state (JIT-UTF-refw-cv, statement 5, over VS-wview-cv's 1 to 4): `btwide::wview_route` asks `wcv_x` (`spec_wview::wcv`: `plain_nl` but for `no_cond` and `no_count`) in place of `vm::bt::has_verb`, and ensures `wcv(p)`; `btcall::plan_view` asks `wcv(p)`, `lemma_wcopy_attempts_cv` lifts `ends_cv` from the copy to `p` (`spec_wview::lemma_wcopy_run_cv`), and `lemma_wcopy_searched` gains the `!plain_nl` arm of `bt_searched` (`verb_searched`). `BtPlan::emit_view` lays the copy out with its context map (`btscope::ctx_of`, as a program with verbs; the layout refuses such a program with an empty one). The plan records that its code is the view's (`BtPlan::view`), and `vm::bt::attempt_in`'s start-unit route (a UTF program with a condition or a counted group goes to the VM at a start on a unit at or above 0x80) leaves such code alone, as it decodes wide characters rather than bail. Such code's bails are profiled only by the plain-route wide-bail profile's window (`Bt::looks` holds for `Cond`, `Repeat` and `NullCheck`), which turns it off after a window of mostly bailing runs. `wview_route` also refuses a view beside a condition or a count when a local item's code can bail (`btwide::cv_bails_x`: a repeat's item, or a local item that is not narrow), so `(\x{10a}.){2,3}z` and `(\x{10a})?(?(1).|b)z` kept the VM rather than pay that window (since BT-wany, their `.` is an `AnyWide`, which is not a local item and does not bail there, so the route takes them). A case-sensitive `Backref`'s loop and a word boundary's or a multiline `^`'s probe are left to the profile. No template or encoder change. `bt_census` (base a1006bb0): testinput4 21 to 23 (`^(\x{00b5})\1{2}$`, `(ΣΆΜΟΣ) \1*`; 1675, 1897); testinput1, 2 and 5 unchanged. golden.txt unchanged |
| VS-wany | A mode-free UTF `.` for the native wide view (JIT-UTF-wany): the view-only `Inst::AnyWide { nl }` (additive, last in the enum, never compiled; `verify` refuses it and the VM fails on it, as `LiteralAlt`), stepped in every state model run by `spec::wany_spec`, `.`'s step in UTF mode whatever `prog.utf` is (`lemma_wany_utf`, `lemma_wany_mode`; `spec_wview::lemma_wany_step` for a view's `AnyWide` over a UTF `.`). The UTF bridge takes it as mode-free (`btutf::reads_ascii`, `lemma_run_view`, `_cv`, `_cvr`), only without `PCRE2_MATCH_INVALID_UTF` (`ref_ok_u`, `anchors_ok`, `vm::bt::utf_looks_x`), as `LiteralAlt`. The view does not produce it yet and the native code refuses it, so the census and golden.txt are unchanged; BT-wany adds the template and the view's arm |
| VS-vlb-u | variable-length lookbehinds in UTF mode in the state model (JIT-UTF-vlb): `spec_vlb::look_v_at` admits a UTF one of at most `btlookn::LOOKN_MAX` characters (`spec_vlbu::vlbu_max`); `vlb_step`'s longest try starts where the VM's walk back by characters ends (`spec_vlbu::vlb_walk`, `spec::back_from`) and `retry_step`'s next try a character on (`spec_vlbu::vlb_next`, `Machine::next_char_end`), so `assert::retry`'s and `vlb::retry_backed`'s VS-vlb statements lose their `!utf` premise. Proof and spec only; native code still refuses them (`vm::bt::bt_scan`, `btvlb::v_ok`). `bt_census` native counts unchanged; testinput4's `(?<=\d{2,3}\|áBC).`, `(?<=á(b?c){3}d)X` and testinput5's `(?<!(\|l ))` move from the Look family to stateless |
| BT-mark part 3, PR1 | the native relation stands for the run with marks (JIT1-btmark3): every template's run equation is stated over `spec_csm::vm_run_csm`, `vm_back_csm` and `vm_rep_csm` with the search's last mark (`btsim::BMem::last`, ghost), through `btnative`'s aliases (`run_t`, `back_t`, `rep_t`, `nomatch_t`, `found_t`, `end_t`, `ret_ok`, `verb_t`); the csm twins of the unfold lemmas (`spec_csm::lemma_csm_group_step`, `lemma_run_csm_look1`, `_ref`, `_napl`, `lemma_back_csm_at`, `_unfold`, `_none`); `rel_core` keeps `B_LAST` in a layout with the mark's words (`blast_ok`, `lemma_blast_keep`, `lemma_blast_vars`); `Nx::HeadM`, a head with another last mark (opaque `lands_m`, `!l.bail && !l.scs`), which nothing produces yet; `ret_ok` and `verb_t` compare the answer without its marks; `btsim::lemma_code_no_mark` gives `lemma_search` the run without marks (`spec_csm::lemma_run_csm_cs`), so `btcall`'s and `lemma_bt_native`'s statements are unchanged. Part 2's gate (`!l.mark`) stays: no template, layout, route or `vm/spec.rs` change, the release library is unchanged, and the census and golden.txt are unchanged. PR2 adds the mark template and lifts the gate, PR3 the route |
| BT-wany | A lone UTF `.` decodes wide characters in native code through the wide view (JIT-UTF-wany, statements 7 to 11): the view takes a lone `Any`, and a lone `AnyNotNewline` under LF or CR, as `AnyWide` (`spec_wview::wanyv_at`, `wany_item`; `btwide::wview_parts`), and `linear/native/btwany.rs`'s template (46 words, 49 with the newline test) steps it: past the window's end or at the newline unit to the backtrack routine, else on over the unit and up to three continuation units after it (a cursor test each, `cmp w9, #0x80` and `#0xc0`), bailing at a fourth. `wany_spec` is the VM's UTF `.`, `next_char_end_spec`, which checks no well-formedness, so the template needs none either and answers as the VM on malformed subjects too. JS3' (`lemma_wany_run`, `lemma_wany_bridge`, `lemma_body_wany`), JS1/JS2 (`lemma_wany_cert`), JS7 (immediates 0x80, 0xC0, 0x0A, 0x0D: `templates` unchanged), the flags rule and the builder, with layer 1's arms; x86-64 from the same operations. The route needs no line: `refw_bails_x` and `cv_bails_x` count local items, which an `AnyWide` is not. `bt_census` (base 243bc49d): testinput4 23 to 27 (the four `^(\x{23a})\1*(.)` forms); testinput1, 2 and 5 unchanged |
| BT-rep-lit | Native code for a greedy or possessive `RepeatOne` over a wide `Literal` (a repeated character at or above U+0080 in UTF mode, `\x{123}{2,4}+`, `\x{100}*`; JIT-UTF-replit): no state-model step is new (`rep_local` admits a literal, which steps and gives back by its length in either mode), so the code is proved against `nonutf(p)`. The body (`btreplit::rlit_insns`): a unit item repeat's structure with the counts in x14 and the item the literal's step (btwide's cursor compares through x15, to the loop's end, then the moves), the floor `x17 + [d]` with block word `d` the minimum's units (`btvalidate::plan`'s `rlit_min_x`); the resume (`rlit_res_insns`): each of the literal's units given back after a floor test that bails, so it bails exactly where `rep_back` is stuck. JS3' (`lemma_rlit_go`, `lemma_rlit_resume`, against `rep_start` and `rep_back`), JS1 and JS2 (`rlit_f`, `rlit_res_f`), JS7 (`wide_unit` immediates), the flags rule and the builders; no new form, operand, checker fact or JS7 disjunct. Layer 1's arms behind `rlit_at` next to the `\R` repeat's; `btreplit::rlit_ok`: one to four units at or above 0x80, no lazy cut. The bridge: `btutf::reads_ascii` asks no reads of a literal repeat's run without the lazy cut (`rlit_free`), and `lemma_step_rep_start` gives its step by `lemma_take_lit_mode`. `bt_scan` takes it (`rlit_scan_x`: not lazy, no `PCRE2_MATCH_INVALID_UTF`). `bt_census`: testinput5 36 to 37 native, 26 to 23 refused, 10 to 12 stateless (the two `X\x{123}{2,4}+b` programs are `spec::specified`, which `bt_scan` never takes); the others unchanged; golden.txt gains 15 `bt` lines, none moves |
| VS-X-c | A lone `\X` in the state model's native runs (JIT-UTF-xg): `spec::vm_run_cs` and `spec_csm::vm_run_csm` take `vm_run_cv`'s `ExtGrapheme` arm (VS-X), on at `xg_next`'s end, else backtracking, for a step's fuel (`spec_xg::lemma_xg_cs_step`, `lemma_xg_csm_step`). `lemma_run_cs`, `lemma_run_cs_nv`, `spec_csm::lemma_run_csm_cs`, `lemma_run_csm_cm` and `lemma_run_csm_cm_nv` take the case, as `AnyWide`'s; a `\X` repeat stays stuck (`spec_xg::lemma_xg_rep_stuck`), so the `cs` family keeps `no_xg` in its premise's first alternative; `lemma_run_cs_c`, `lemma_back_cs_c` and `lemma_rep_cs_c` ask for `no_xg`, as `vm_run_c` has no `\X` arm, and their native callers have it from `plain`. Spec and proof only; `bt_scan` still refuses `\X`, so the census and golden.txt are unchanged |
| BT-X | A lone `\X` in native code, in both modes (JIT-UTF-xg, statements 5 to 11): outside UTF mode a cluster is a CR LF pair or one unit (`cg_pcre2_unicode::props::lemma_latin1_gb`, by `compute_only` over the tables: no Latin-1 character is Extend, SpacingMark, ZWJ, Prepend, Hangul or a Regional_Indicator; `btxg::lemma_xg_byte`), and `linear/native/btxg.rs`'s template (12 words: the bound, the unit, a CR's LF inside the window; 21 with the bail class, which bails at a unit at or above 0x80 at the position or after it inside the window) steps it. JS3' (`lemma_xg_run`, `lemma_body_xg`, over `run_t`'s `vm_run_csm` arm, VS-X-c), JS1/JS2 (`lemma_xg_cert`), JS7 (immediates 0x0D, 0x0A, 0x80: `templates` unchanged), the flags rule and the builder, with layer 1's arms; x86-64 from the same operations. The UTF bridge: `btutf::reads_ascii`'s arm (`btxg::xg_reads`), `lemma_xg_mode` (over units below 0x80 the UTF cluster ends where the 8-bit one does), `lemma_run_view_cv`'s and `lemma_cv_ends`' cases, `cv_okl` refusing only a `\X` repeat, and the lazy cut's case (`btcut::lemma_run_cut`, `btxg::lemma_xg_cut`). The route: `bt_scan` takes a lone `\X` beside no recursion (its postcondition `no_xg_hidden` becomes `btxg::no_xg_rep`), laid out with verbs; `utf_looks` asks a `\X` for no recursion. A `\X` repeat stays refused. `bt_census` (base a85ce727): testinput4 27 to 29 (`^\X(.)`, `^\X`), testinput5 37 to 41 (`^\X` twice, `\X`, `\Xa`); testinput1 and 2 unchanged. golden.txt gains 6 `bt` lines, none moves |
| BT-mark part 3, PR2 | the `(*MARK)` template in the proved code, part 2's gate lifted (JIT1-btmark3, statements 9 to 15): a mark-setting verb stores its name's index (the data word at `d0 + n`; `btvalidate::plan` lays the names' indices first) into the mark variable with the trail's charge and into `B_LAST`, then pushes its verb frame (`btsim::mark_insns`), and lands at `Nx::HeadM` over the last mark it set (`btverb::lemma_mark_step`, `lemma_vm_mark`, `btnative::lemma_blast_set`); `verb_ok`, the resume templates and the resume lemmas take `spec::verb_kind_m` and `btscope::vscope_m`, a `(*MARK:NAME)` backtracking on as a marker; the next start unsets the mark; `bt_code_u`'s `!l.mark` is `l.mark ==> btsim::mark_lay(p, l)` (no bail class, no non-atomic lookaround's frames, the view kept, outside UTF mode, no recursion, no variable-length lookbehind, no `(*ACCEPT)`), and `btvalidate::layout_base` lays a program with a mark-setting verb out with the mark's words. Nothing maps one: `btemit::emit_layout` and `check_bt_program` refuse such a layout, and `lemma_search`, `lemma_bt_native` and `bt_program_code` ask `!l.mark`. In a layout with the mark's words `ret_ok` and `verb_t` compare the answer's marks too (`btnative::ret_marks`, `verb_marks`, through `dec_mark`). The release library, the census and golden.txt are unchanged |
| BT-mark part 3, PR3 | a program with a mark-setting verb (`(*MARK:NAME)`, a named `(*COMMIT)`, `(*PRUNE)` or `(*THEN)`) in native code, outside UTF mode, with no recursion, `(*ACCEPT)`, `(*SKIP:NAME)`, non-atomic lookaround, variable-length lookbehind or scan_substring beside it (JIT1-btmark3, statements 16 to 20): the search with marks (`btnative::searched_m` over `spec_csm::vm_run_csm` from `B_LAST`'s mark, one start a call); `btemit` and `check_bt_program` take a layout with the mark's words (layout figures from `d0`); `btcall::bt_block0` states `B_LAST` and the mark variable under `ll.mark`, and `bt_searched` gains the opaque `mark_searched` (over `spec::vm_run_cm`, `ends_cm`), its earlier arms under `no_mark`; `witness::lemma_run_m_matched` keeps the driver's matched statement. The route: `bt_scan` takes such a program, `bt_covered` and `btscope::ctx_of` map it, `Bt::new` checks the plan's layout and map once (`mark_route`), and `vm::bt::attempt_mark` writes the call's last mark into `B_LAST` (section 3.2), runs the code and copies the marks out (`btcall::mark_words`, bailing on a word that is no mark's), its answer `attempt_ran_cm`'s. Mark programs stay off the native search and the lean entry, and a memoizing one's attempts are the VM's. The census moves 1 program (testinput2:7765) and golden.txt gains its `bt` line; `pcre2_get_mark` after `pcre2_jit_match` is the VM's (capi `a_mark_program_runs_native_code_and_reports_its_marks`) |
| BT-look-cond-u S1 | lookaround groups in UTF mode in native code beside conditions on the capture state, counted groups' tests, empty-iteration checks, atomic groups and unnamed verbs they do not enclose, with no recursion (JIT1-bt-look-cond-u): `btutf::anchors_okc` takes `btutfg::anchors_okg`'s lookaround clause and `btutf::verbs_u` asks that no lookaround encloses a verb (`btutf::no_encl_verb`, checked by `vm::bt::no_encl_verb_x` in one pass, linear whatever the nesting) in place of every lookaround being a one-step one; `btutf_ctx::lemma_ca_look_start`, `lemma_ca_look_past` and `lemma_ca_look_end` carry the contexts through a group's step (`spec::lemma_run_cs_group`'s facts); `lemma_run_view_cv` sends every group instruction to `lemma_grp_view_cv` (`btutfg::lemma_group_same`, unchanged) and `lemma_back_view_cv` steps onto a lookaround's mark through `lemma_mark_cv` (a negative one's past its end, a positive one's popped); `btsim::group_ok` takes the bail class beside verbs for a lookaround group (`btvalidate::group_ok_x`, one line), and `btsim::looks_same` (`look_g_at` the same in both modes, no `look_c_at`) carries `lemma_code_nonutf_v`'s context map, instructions and verbs' scopes to `nonutf(p)`; `vm::bt::utf_looks` admits a group in a program of the plain route or with no recursion. No template, form, operand, layout code or `vm/spec.rs` change; `bt_scan` not edited. `bt_census` (base 2f9f7101): testinput1, 2, 4 and 5 unchanged; testinput1 and 2 recompiled with UTF: native 507 to 510, refused 280 to 277 (`\A(*pla:.*\b(\w++))(?>.*?\b\1\b){3}`, `^(?>.*?([A-Z])(?!.*\1)){26}`, `^(?=.*(?=(([A-Z]).*(?(1)\1)))(?!.+\2)){26}`); golden.txt unchanged. A verb inside a lookaround, an assertion condition and a lookaround group beside recursion stay on the VM in UTF mode |
| BT-look-cond-u S2a | lookahead assertion conditions in UTF mode in native code, with no recursion, beside what S1 admits (JIT1-bt-look-cond-u, "S2a"): `btutf::reads_grp` falls through `group_step`'s `Stuck` to `spec::cond_step` and `reads_back` follows `spec::mark_cond` to the "no" branch (`grp_next_reads`, `mark_next_reads`), which the condition templates keep (`btgroup::lemma_cend` names its landing); `btutf::anchors_okc` admits `spec::look_c_at`, the same in both modes (`lemma_okc_looks`), and `lemma_group_same_c`, `lemma_cond_same` and `lemma_cond_ge` give the steps, `btutf_ctx::lemma_ca_cond_past` and `lemma_ca_look_end` the contexts; `lemma_grp_view_cv`, `lemma_mark_cv`, `lemma_cv_ends` and `lemma_cv_back_ends` take the condition's arms; `btsim::group_ok`'s bail-class clause refuses only a lookbehind condition (`btvalidate::group_ok_x`'s `bail_ok`, one line) and `btsim::looks_same` says `look_c_at` agrees in both modes; `vm::bt::utf_looks` admits `look_c_at(p, k) && no_recurse(p)` and `bt_scan` loses its `no_look_c` ensures conjunct, `scan_lc` its `p.utf ||` refusal and `scan_flags` its `lc ==> !p.utf` line (the per-arm helpers). No template, form, operand, layout code or `vm/spec.rs` change. `bt_census` (base db6ffdfd): testinput1, 2, 4 and 5 unchanged; testinput1 and 2 recompiled with UTF: native 510 to 549, refused 277 to 236 (`^(?(?=abc)\w{3}:\|\d\d)`, `(?(?!a)b\|a)`, `(?(?=c)c\|d)++Y`, `^.*?(?(?=a)a\|b(*THEN)c)`, ...); golden.txt unchanged. A lookbehind condition whose alternatives differ in length, such as `(?(?<=aa.b\|ab)b).b` (among the 39), is compiled as a lookahead-kind condition around a `Split` of fixed-length lookbehind groups, so it takes code here, its lookbehind groups run as S1's do; lookbehind-kind conditions (`LookKind::Behind` with `cond_no`: one length, as `(?(?<=foo)..)` and `(?(?<=ab\|cd)..)`, or a variable length, as `(?(?<=a\w?)..)`; S2b), verbs inside lookarounds or conditions' assertions (S3) and conditions beside recursion stay on the VM in UTF mode |
| BT-look-cond-u S3 | unnamed cutting verbs inside lookaround groups and lookahead conditions' assertions in UTF mode in native code, with no recursion, beside what S1 and S2a admit (JIT1-bt-look-cond-u, "S3"): S2b's guard on a `(*THEN)`'s cut becomes `btutf_ctx::cut_static`, the agreement of the static and dynamic boundary of every cutting verb under every context map, which `btutf::reads_back` (and `btcut::lemma_back_cut`) asks of every cut; `btutf_ctx::lemma_ca_cut` gives it from the contexts (`spec::lemma_static_boundary_ctx` beside `lemma_then_boundary_ctx`) and `btutf::lemma_verb_back_cv` takes it for every cutting verb; `btutf::lemma_reads_vback` takes the landing `btverb::lemma_verb_resume` names with no `verbs_u` premise; `btutf::verbs_u` and `vm::bt::verbs_u_x` drop the enclosure condition (`btutf::no_encl_verb`, `vm::bt::no_encl_verb_x`, `btutf::lemma_vb_none` and its helpers retired). No template, form, operand, layout code or `vm/spec.rs` change; `bt_scan` not edited. `bt_census` (base 6ad32f36): testinput1, 2, 4 and 5 unchanged; testinput1 and 2 recompiled with UTF: native 549 to 586, refused 236 to 199 (`^(?=a(*SKIP)b\|ac)`, `(?<=a(*THEN)b)c`, `(?!b(*COMMIT)a)bn\|bnn`, `^(?(?=a(*THEN)b)ab\|ac)`, `(?(?!b(*SKIP)a)bn\|bnn)`, ...); golden.txt unchanged. Verbs beside recursion, lookbehind conditions (S2b), `(*ACCEPT)`, marks and named verbs stay on the VM in UTF mode |
| BT-sr-u | A script run's check (`ScriptRun`) in UTF mode in native code, by an ASCII-only bail form (JIT-UTF-sr): with the bail class, `linear/native/btsru.rs`'s template (13 words, `sru_insns`) loads the run's start into x11 and walks x15 back from the position to it, each unit loaded (`cmp x15, x1; b.hs` first, never taken: the certificate's bound for the load), to the bail exit (status 3) at a unit at or above 0x80, one call charged for each. Where it goes on, every unit of the run is below 0x80 (`sru_ascii`), and such a run passes in either mode (SC1-L1 for the layer-1 program, SC1-A, `script_run::lemma_sr_next_ascii`, for the UTF program). JS3' (`lemma_sru_loop`, `lemma_body_sru`, over `btnative::run_t`), JS1/JS2 (`sru_f`, `lemma_body_sru_cert`), JS7 (0x80, `templates::wide_unit`), the flags rule and the builder, with layer 1's arms on `l.bail`; x86-64 from the same operations. The bridge: `btutf::reads_ascii`'s `ScriptRun` arm (`btsru::sr_reads`), `lemma_run_view_cv` and `lemma_cv_ends` cases (`lemma_sru_mode`), the lazy cut's (`btcut::lemma_run_cut`, `lemma_sru_cut`), `cv_okl` no longer refusing it; `bt_scan` takes it in UTF mode, `utf_looks` asks it for no recursion (`btutf_rec::cv_okr` still refuses it). `(*ACCEPT)` in UTF mode and the wide view (`btwide::wcv_x`) stay refused. `bt_census` (base 2f9f7101): testinput4 27 to 44 (13 UTF programs, and 4 non-UTF ones native since BT-sr that the census had counted refused, now skipped as a family), testinput5 37 to 39; golden.txt gains 15 bt lines, none moves. Of the 13, `^(*sr:\x{2e80}*)\x{2e80}` gets code that no call runs: every match starts on its first unit 0xe2, and `native_attempt`'s wide-start route gives an attempt there to the VM |
| BT-ref-iu | A caseless `Backref` under UCP outside UTF mode in native code (JIT-UTF-foldu), through BT-ref-i's template unchanged with another fold table: `btvalidate::fold_of` gives a UCP program `btfoldu::foldu_of`'s table (each unit's least partner below 256), and layer 1 admits the reference under `btfoldu::foldu_lay` beside `btsim::fold_ok` (`btsim::inst_ok`'s arm): no bail class, neither Turkish casing nor `CASELESS_RESTRICT`, and `foldu_part`, the table deciding `spec::caseless_eq_spec` for every pair of units below 256, which `foldu_of`'s postcondition proves (`btfoldu::lemma_foldu_part`: `cg_pcre2_unicode::case::lemma_latin1_case` evaluates the case tables below 256 `by (compute_only)`, and each unit's class there is itself and at most its other case), carried as `btfoldu::foldu_tab` in `btsim::fold_is`, so the shipped path's `btfoldu::foldu_lay_e` reads only the flags and options; `btfoldu::foldu_ok_x`, the check through `btrefw::wclass`, runs only on the tests' `layout_x` path. The bridge `btfoldu::lemma_walk_fold` makes `spec::refu_walk(false, ..)` the loop's `btrefi::refi_text`, and `lemma_refk_text` the step `spec::ref_end_k` in both modes, which `btrefi::lemma_body_refi_on` takes; JS1, JS2, JS7 and x86-64 are BT-ref-i's. `bt_scan` refuses a caseless `Backref` only in UTF mode under UCP or `CASELESS_RESTRICT`. `bt_census`: testinput5 37 to 38 (`(\xc1)\1` /i,ucp), testinput4 unchanged |
| BT-propl | A UTF `\p{..}` or `\P{..}`, or an item no unit passes, inside a lookbehind of one length above zero with no lookahead between, in native code: a route only, no template, form, operand, checker fact or state-model step changes, and the code answers as the VM whatever the route says (`BtPlan::emit`'s proofs). `vm::bt::any_no_unit_x` skips such an item in a program with no recursion: its postcondition gives every property it lets through `spec::no_recurse` and `vm::bt::behind_guarded` (the innermost enclosing lookaround, the first `LookStart` back whose `LookEnd` is past the item, is a `fixed_behind` one, `min == max > 0`), which `behind_guarded_x` decides within a budget (ensures `r ==> behind_guarded`, and `r == behind_guarded` while fuel remains): its walks back share `vm::bt::ROUTE_FUEL` instructions (`1 << 16`) per call of `any_no_unit_x`, so the route reads at most `2 n + ROUTE_FUEL` instructions, and once the fuel runs out a guarded item counts as unguarded and the program keeps the VM. There the lookbehind's start bails at any unit at or above 0x80 it walks back over before the body runs (a group's through `btsim::gwide`, the bail class and a length above zero, BT-lbu-c's `btlookn::wguard_insns`; a one-step one through `btsim::look_at_insns`, the unit before the position for a length of 1, else the same guard), so the item reads only units below 0x80 and never bails itself. `bt_census`: testinput4 native 44 to 48, refused 24 to 20, `nounit-utf` 9 to 5 (`(?<=A\p{Nd})XYZ`, `(?<!\pL)XYZ`, `(?<=[\x{100}\x{200}])X`, `(?<=[\x{100}\x{200}]{3})X`); testinput5 unchanged; golden.txt unchanged. The `\p{..}` repeats (`\p{Nd}*+(..)`, `^\pN{3,}+(.)`) stay on the VM until a wide property template |
| BT-ref-tk | A caseless backreference under Turkish casing in UTF native code, through the wide view (JIT-UTF-reftk): the view's `BackrefWide` steps as `refu_walk(true, ..)` with the program's options, Turkish casing included, so its compare (`btrefw::refw_walk` with `tk`) takes Turkish casing itself, with no state-model change and no bail on Turkish text. Under it the template's keys are `I` and `i` first (`tk_keys`), each class `kclass`'s (`I` with U+0131, `i` with U+0130, U+0130 with `i`, U+0131 with `I`; others `wclass`), and the bail check sends a group's `I` or `i` to the keys too (four words after its first branch: `cmp w9, #0x49; b.eq; cmp w9, #0x69; b.eq`), so `i` meets `I` as a mismatch and U+0130 as a match; without it the words are BT-refu-wide's. JS3' (`lemma_refw_walk` under any Turkish option over `lemma_kclass`), JS1/JS2 (`refw_head33_f`, `lemma_refw_loop_at_t`), JS7 (`templates::cmp_const` gains `I` and `i`, the compare's constants, not the pattern's), the flags rule and the builder; `refw_core` asks `btutf::refu_ascii_t` (no Turkish clause), layer 1's own `refu_ascii` unchanged. The route: `btwide::tk_ref_x` (a UTF program under Turkish casing with a caseless `Backref`) answers `has_wide_x`, and `vm::bt::make` takes such a program only through its view. `bt_census` (base 85a41306): testinput5 native 39 to 40 (`(*TURKISH_CASING)(.) \1`), `BackrefCaseless` 2 to 1; testinput1, 2 and 4 unchanged; golden.txt unchanged |
| BT-accept-u S1 | an unnamed `(*ACCEPT)` in UTF mode in native code, with no recursion (JIT1-bt-accept-u): `btutf::verbs_u` admits `spec::accept_at` (checked by `vm::bt::verbs_u_x`); `btutf::reads_ascii`'s `Verb` arm follows `accept_end` and `accept_step` (`reads_accept`, `lemma_reads_accept`), and the cut theorem's (`btcut::lemma_accept_cut`); the contexts (`btutf_ctx::lemma_ca_accept`), the cv bridge's `(*ACCEPT)` step (`btutf::lemma_accept_view_cv`, `lemma_cv_accept_ends`); `btsim::bail_nv` is `(no_accept && no_verb) \|\| verbs_ua`, `lemma_inst_nonutf`'s `(*ACCEPT)` arm `lemma_accept_ok_same` (the enclosing lookaround is one outside UTF mode too, since `look_g_at` and `look_c_at` ask more in UTF mode; no `looks_same`); `btnative::lemma_head_step` keeps the read set at the `(*ACCEPT)`'s landing with the bail class; `btvalidate::layout_base` refuses the bail class beside an `(*ACCEPT)` only where `verbs_u_x` fails; `vm::bt::scan_acc` refuses a UTF program only where `verbs_u_x` fails, `scan_flags` asks `acc && utf ==> verbs_u`, `bt_scan`'s UTF ensures is `(no_verb && no_accept) \|\| verbs_u`. No template, form, operand, checker fact or `vm/spec.rs` change. `bt_census` (base 85a41306): testinput1 and 2 unchanged, testinput4 44 to 45 and testinput5 39 to 40 (`^(*sr:.*(*ACCEPT)ZZ)`, `^(*sr:.*(*ACCEPT))`); testinput1 and 2 recompiled with UTF: native 586 to 606, refused 199 to 179 (`(.(*ACCEPT))*5`, `(?<=a(*ACCEPT)b)c`, `^(?(?=(a)(*ACCEPT))abc\|def)`, `((?<=((*ACCEPT))X)\1?Y)\1`, ... 20 programs); golden.txt gains the two `bt` lines of testinput4 and testinput5's script runs, none moves. An `(*ACCEPT)` beside recursion (S2), a named `(*ACCEPT)`, marks and named verbs stay on the VM in UTF mode |
| BT-accept-u S2 | an unnamed `(*ACCEPT)` beside recursion in UTF mode in native code (JIT1-bt-accept-u, "S2"), where every verb is one (`btutf::acc_only`, checked by `acc_only_x`): `btutf_rec::cv_okr` takes `Verb ==> accept_at`; the bridge's `(*ACCEPT)` step (`btutf_rec::lemma_accept_view_cvr`: no lookaround group or assertion condition in either mode, so `accept_look` is `Stuck` in both, and the open call's return the same, `btsim::lemma_accept_ret_same`) and `lemma_cvr_accept_ends`; `btsim::bail_nv` takes `acc_only`, `lemma_inst_nonutf` no longer asks `no_accept \|\| acc_norec`, `lemma_accept_ok_same` carries `acc_rec_ok` to `nonutf(p)`; `btaccept::lemma_acc_rec` ensures `acc_nx`, so `btnative::lemma_head_step` keeps the read set at BT-accept-rec's landing; `btvalidate::layout_base` reads `btutf::verbs_ur_x`; `vm::bt::utf_looks`, `utf_looks_x`, `scan_acc`, `scan_flags` and `bt_scan`'s UTF ensures read `verbs_u \|\| acc_only`. No template, form, operand, checker fact or `vm/spec.rs` change. `bt_census` (base 570b8a59): testinput1, 2, 4 and 5 unchanged; testinput1 and 2 recompiled with UTF: native 606 to 613, refused 179 to 172 (`(?:(?1)\|B)(A(*ACCEPT)XX\|C)D`, `(?1)(?:(b(*ACCEPT))){0}`, `(?1)(?:(b(*ACCEPT))){0}c`, `(?1)(?:((*ACCEPT))){0}c`, `(?1)c(?(DEFINE)((*ACCEPT)b))`, `^ (?(DEFINE) (..(*ACCEPT)\|...) ) (?1)$`, `(?1)#(?(DEFINE)(a(.(*ACCEPT).)b))`); golden.txt unchanged. An `(*ACCEPT)` inside a lookaround group or beside another verb with recursion stays on the VM in UTF mode |
| BT-grp-ur | atomic groups and lookaround groups (`spec::look_g_at`) beside recursion in UTF mode in native code (JIT1-bt-grp-ur): `btutf_rec::cv_okr` takes `btutfg::anchors_okg` in place of `btutf::anchors_okl`; the bridge carries `spec_napl::no_closed` of its stack, and a group's start or end goes to the new `btutf_rec::lemma_grp_view_cvr` (the same step in either mode over any stack, recursion's marks included, a lookbehind's walk back over units below 0x80, `btutfg::grp_back`: `btutf::lemma_group_same_c`, `btutfg::lemma_group_ge`); `lemma_back_view_cvr` takes a lookaround group's mark, `lemma_accept_view_cvr` a lookaround's landing, and `at_rec_stack` groups' marks (`lemma_cvr_grp_ends`); `btcall::lemma_bt_native_is` proves `cv_okr` through `lemma_utf_okg_rec`, and `lemma_attempt_cv` gives both bridges `no_closed` of the empty stack; `vm::bt::utf_looks` and `utf_looks_x` take a lookaround group with no mode condition and drop the atomic group's `no_recurse`. No template, form, operand, layout code, checker fact, validator check or `vm/spec.rs` change (`btvalidate::layout_base` and `lemma_resume_len` go to provers of their own, for headroom). `bt_census` (base 5dcd1cbb): testinput1, 2, 4 and 5 unchanged; testinput1 and 2 recompiled with UTF: native 613 to 629, refused 172 to 156 (`(?<=b(?1))(a)`, `(a)(?<=b(?1))`, `^(a)(?1)++ab`, `(?>this line\s*((?R)\|)\K)`, ... 16 programs); golden.txt unchanged. Verbs beside recursion in UTF mode but unnamed `(*ACCEPT)`s (BT-verbs-ur), assertion conditions and script runs beside recursion stay on the VM in UTF mode |
| BT-rep-lit-2a | A greedy or possessive repeat of a wide literal beside the wide view's `BackrefWide` or a condition (JIT-UTF-replit, statement 12): a route, not a proof. `btwide::rlit_item_x` names the `Literal` of a `RepeatOne` that `btreplit::rlit_scan_x` takes, which `refw_bails_x` and `cv_bails_x` no longer count as a local item that bails (its code, `rlit_insns`, has no bail compare), so caseless `(\x{10a})(?-i:\x{20ac}*)\1` and UTF `(?i:(\x{10a}))?(?(1)\x{20ac}*\|b)z` take the view's code; a lazy repeat's item, and a repeat of a caseless wide character (a `CharCaseless`, even `\x{20ac}`'s), still count. No contract changes. `bt_census` unchanged (consumer coverage); its emit-path list asks `btemit::emit` of a program with a repeated wide literal (`rlits`) |
| BT-verbs-ur | unnamed `(*COMMIT)`, `(*PRUNE)`, `(*SKIP)` and `(*THEN)` beside recursion in UTF mode in native code, where `spec::rv_verbs` admits them (JIT1-bt-verbs-ur; BT-recurse-v's and BT-recurse-then's verbs, with the bail class): `btutf_rec::cv_okr` takes `rv_verbs` and a `Verb` that `verb_kind` names; a verb pushes its choice point in either mode (`lemma_verb_view_cvr`), and backtracking onto it cuts at the same boundary in both (`lemma_verb_back_cvr`, the read set's guard from the new `btutf_ctx::lemma_cut_static_rv`); `btcall::lemma_bt_native_is` proves `cv_okr` through the new `lemma_utf_cvr`, `lemma_attempt_cv` takes `spec::lemma_run_cs_nv` with recursion directly, and `lemma_verb_answers_u` answers a verb's outcome with recursion as without (its `assert(false)` and the `lemma_cvr_ends` family, no caller left, deleted); `btutf::verbs_rv` (and `verbs_rv_x`) widens `verbs_ur` and `btsim::bail_nv`; `btverb::lemma_resume_rec` ensures where the resume lands at the open call's mark, for the read set's verb arm (`btnative::lemma_back_step`); `vm::bt::utf_looks`, `utf_looks_x`, `scan_verb`, `scan_acc`, `scan_flags` and `bt_scan`'s ensures read `verbs_ur`. No template, form, operand, layout code, checker fact, validator check or `vm/spec.rs` change. `bt_census` (base d6ea0492): testinput1, 2, 4 and 5 unchanged; testinput1 and 2 recompiled with UTF: native 629 to 637, refused 156 to 148 (`(?1)(A(*COMMIT)\|B)D` twice, `(a(*COMMIT)b){0}a(?1)\|aac`, `^.*? (?1) c (?(DEFINE)(a(*THEN)b))`, ... 8 programs); golden.txt unchanged. Named verbs, marks, verbs inside a negative lookaround or a condition, a `(*THEN)` in an alternation, assertion conditions and script runs beside recursion stay on the VM in UTF mode |
| VS-propw | A mode-free UTF `\p{..}` for the native wide view (JIT-UTF-propw): the view-only `Inst::PropWide { prop, negated }` (additive, last in the enum, never compiled; `verify` refuses it and `Machine::step` answers `ERROR_INTERNAL` for it). Unlike `AnyWide` it is a `spec::local_item` (where its property converts, `spec_propw::propw_local`) and a `unit_item`, whose step reads the character as UTF mode does (`char_at_spec(s, true, pos)`) and tests `Prop`'s property, and whose give-back is one UTF character back, whatever `prog.utf` is (`lemma_propw_mode`, `lemma_propw_utf`); so its `RepeatOne` is a `rep_local` repeat with no new repeat semantics (`lemma_rep_propw`). It is no one-step lookaround's body (`look1_at`, `look1_utf_body`). The witness's width equalities outside UTF mode (`witness::lemma_local_move`, `lemma_take_move`) exclude it and hold as `>=` for it; the witness automaton steps a lone one by an item edge (`witness::edge`), the start analyses (`starts::start_at`, `lead_at`, `check_start`, `check_lead`) find no start in it, `btnapl::local_x` mirrors its `local_item` arm, and `Machine::give_back` and `item_back` ask that their item is none. `spec_wview::propw_at` (a `Prop`, a repeat's item included, never a lookaround's body) and the run lemmas' arms take it; the view does not produce it yet and the native code refuses it, so the census and golden.txt are unchanged; BT-propw adds the template and the view's arm |
| BT-link S1 | The call link's checker operands and facts (JIT-BT-link): `check::wf_bt` admits `ldr x16, [x3, #8k]`, `str x16, [x3, #8k]` and `sub x16, x16, #imm`; `btcheck::Facts` gains `g4`, `le7`, `lk` (the link guard's bounds), `a9` (`and x9, x16, #7`) and `al16` (`cbnz x9` not taken: x16 word-aligned, `btcheck::t_cbx9`), and `fx` from `lk && al16`, `cmp x16, x4` and `hs` (`btcheck::t_link`); `fx` now also says x16 is a frame pointer (`btcheck::fp16`), and `xbtm::xbt_al` keeps only x6's alignment, a frame load at x16 taking x16's from the facts. No template uses the forms: census and golden.txt unchanged. S2 keeps the link word, S3 and S4 read it |
| VS-nlw | A mode-free UTF `\R` for the native wide view (JIT-UTF-nlw): the view-only `Inst::NlWide` (additive, last in the enum, never compiled; `verify` refuses it and the VM fails on it, as `AnyWide`), stepped in every state model run by `spec::nlw_next`, `nl_end(s, true, bsr, pos)` whatever `prog.utf` is (`lemma_nlw_utf`, `lemma_nlw_mode`; `spec_wview::lemma_nlw_step` for a view's `NlWide` over a UTF `\R`). The UTF bridge takes it as mode-free, only without `PCRE2_MATCH_INVALID_UTF` (`ref_ok_u`, `anchors_ok`, `vm::bt::utf_looks_x`), as `AnyWide`. `spec_wview::nlw_at` (a lone `AnyNewline`) joins `wview_rest`, and the run lemma with counts and conditions asks `wcv_nl` (`wcv` without `nl_free`), stepping a kept `\R` and a `\R` repeat alike in both (`nlrep::lemma_nrep_same`). The view does not produce it yet and the native code refuses it, so the census and golden.txt are unchanged; BT-R-utf adds the template and the view's arm |
| BT-R-utf, a lone UTF `\R` | A lone UTF `\R` matches the wide newlines in native code through the wide view (JIT-NL-utf; the view and its answers JIT-UTF-nlw statement 6): the view gives it as `NlWide`, and `linear/native/btnlu.rs`'s template steps it: under `BSR_UNICODE` 53 words (CR with an LF after it, LF, VT, FF, C2 85, E2 80 A8 and A9 through `btwany`'s cursor reads, then `btwide::adv_insns` of three, two or one units; anything else, a lone 0x85 and cut sequences included, backtracks; no bail), under `BSR_ANYCRLF` `btnl::nl_insns(.., false)`. The bridge holds on any subject (`lemma_nlu_bridge` over `spec_lalt::lemma_enc_read` and `lemma_read_enc`; `lemma_nlu_crlf`), so no validity premise. JS3', JS1/JS2, JS7 (immediates 0x0A to 0x0D, 0x80, 0x85, 0xA8, 0xA9, 0xC2, 0xE2: `templates` unchanged), the flags rule and the builder, with layer 1's arms; x86-64 from the same operations. The route: `vm::bt::scan_nl` takes a UTF `\R` (a repeat's stays refused, `btnlrep::nlrep_scan_x`), `make` tries the view (`btnlu::nl_view_x`). `bt_census`: testinput5's `(\R)*(.)` (memo) moves; testinput1, 2 and 4 unchanged; a `CENSUS_PATTERNS` pass over the UTF `\R` lines moves `^a\Rb`, `a\Rb`, `\R`, `\R\R`, `(*CRLF)(*UTF)(*BSR_UNICODE)a\Rb`, `(*BSR_ANYCRLF)a\Rb` and `(\R)*(.)`; a verb beside a UTF `\R` keeps the VM (the view takes no verb) |
| K-look | A wide caseless pair as a one-step lookahead's body in native code (JIT-UTF-klook): `spec_wview::klook_pre`/`klook_at` view the `CharCaseless` body of a UTF `look1_at` lookahead (ahead, `plain_nl` program) as the `LiteralAlt` over its members; in the view the lookahead is a `spec::look_g_at` group, which the native code runs (BT-group). `lemma_wview_run` and partners now state "where `w`'s run answers within `fuel` steps, `p`'s answers the same" over stacks with no group mark (`lemma_klook_unfold`: three steps of `w`, one of `p`; `spec::lemma_run_c_fuel`), `lemma_wcopy_run_cv` takes K-look through `spec::lemma_run_cv_c`; `btcall` unchanged. `btwide::wview_route` admits a `LookStart` whose body is such a pair (`klook_x`). `bt_census` (main 8b29782d): testinput4 49 to 50 native (`(?=Я)` /i,utf, 2571); t1, t2, t5 unchanged. golden.txt unchanged |
| BT-R-rep-utf, a repeated UTF `\R` | A greedy or possessive UTF `\R` repeat under either `\R` convention gets native code through the wide view (JIT-NL-rep-utf, on VS-nlw-rep's state model, JIT-NL-rep-utf-vs): the view gives its item as `NlWide` (`spec_wview::nlw_at`), and `linear/native/btnlu2.rs` lays it out as `btnlrep`'s body and resume with wide loops: `nlu2_insns` (58 words under `BSR_UNICODE`, the wide newlines with no cursor; a newline leaves x8 unchanged, a near miss charges one call before it moves back), `nlrw_loop` (its count in x15), the body `nlrepw_insns` and the resume `nlrepw_res_insns` (`btnlru::nlru_give`, one UTF character back and a CR LF's CR), with JS3' against `nrep_start` and `nrep_back` in UTF mode, JS1/JS2, JS7 and the flags rule; no new form, operand or checker fact. The read-set bridge takes it (`btutf::reads_ascii`/`reads_back` over `nrep_start`/`nrep_back`, `cv_okl` without its `NlWide` clause); `btsim::inst_ok`'s arm (`btnlu2::nlrepw_ok`) asks a layout with verbs (`spec_nl::plain_nl` asks `nlw_free`) and no recursion, and the scan's chain leaves it out. The route: `btnlrep::nlrep_scan_x` takes it in UTF mode. Under `BSR_ANYCRLF` the body is `btnlrep`'s one-unit loops (`btnlu2::nlrepv_insns`; `lemma_take_nl_crlf`: a UTF `\R` run is the run outside UTF mode there) and the give-back stays UTF's. `bt_census`: testinput5's UTF `\R` repeat moves; the `CENSUS_PATTERNS` pass over the UTF `\R` lines moves 13 (4 to 17 native); a lazy one keeps the VM |
| BT-link S2 | The call link kept (JIT-BT-link, S2; section 3.5): in a layout with recursion, block word `btsim::blink` holds the innermost open call's frame end, zeroed by the entry stub, set by a call and a call's resume, put back by a return and a group end's reload from its mark, and carried in every call's and group mark's aux word (`btlink::link_ok`, in `btnative::rel_core`). The layout adds `rec` (data words from `blink + 1`) and keeps vlb out beside recursion (`btrecurse::rec_vfree`). No template reads the word: golden.txt changes only in programs with recursion |
| BT-stateless | Native searches for a `spec::specified` program (JIT1-bt-stateless): a route, no template, form, operand, checker fact or state-model step. `vm::bt::bt_scan` ends `stateful \|\| look \|\| btstateless::stateless_scan_x(p)`, which takes a program every instruction of which is a local item, an anchor, a word boundary, a control item or a `RepeatOne` over a moving local item (`btstateless::sl_at`); `lemma_stateless_specified` proves it `specified` and `lemma_stateless_scan` gives what `bt_scan` ensures of every program it takes (`specified_c`, `no_mark`, `plain`, `no_sr`). `bt_scan` and `bt_covered` no longer ensure `!specified`; `vm::bt::Bt` carries `stateless` and `attempt_in` returns `None` for it, as `exec_attempt` promises more of a specified program's attempt (`exec::attempt_ran`'s `run_within`) than a native answer carries: its attempts stay the VM's, and its code serves the native searches (`native_search`, `native_search_ov`, the lean entry), whose answers are the state model's over every start. Both searches refuse memo points, so `vm::bt::make` makes no code for a stateless program with memo points, which keeps the VM's routes. `bt_census`: 33 programs to native code (3.12) |
| BT-vlb-u (c), the UTF read-set bridge | The read-set bridge (`btutf::lemma_run_view_cv`, `lemma_back_view_cv`) takes a UTF variable-length lookbehind (`spec_vlb::look_v_at`, VS-vlb-u) (JIT-UTF-vlbu): `reads_grp` falls through to `btutf_vlb::reads_vlb` (`spec_vlbu::vlb_window`: the units the longest try walks back over, and with an empty length the unit at the position, below 0x80; then the reads of where `vlb_step` goes), `reads_back` steps a retry frame as `vm_back_cv` does and a vlb mark as a group's, `frame_ok` asks a retry frame `spec_vlbu::retry_ok`; the bridge's admission `cv_okv` is `cv_okl` or `cv_okw` (`look_v_at` starts, and then no verb). Proof and spec only: native code still refuses these lookbehinds (BT-vlb-u parts a, b, d, e), so `bt_census` and golden.txt are unchanged |
| BT-scs-u (a), the read set over scs and non-atomic lookarounds | `btutf::reads_grp` falls through to `btutf_scs::reads_nsv` (JIT-UTF-scs): in a program with a scan_substring or a `spec_napl::look_n_at` lookaround, `reads_nsl` (the vlb window; where `napl_step` goes; where `scs_step` goes, over the view it leaves in force; else `reads_vlb`), in any other `btutf_vlb::reads_vlb` (`lemma_reads_nsv_vlb`); `reads_back` admits `mark_ok` marks (scs and napl marks, closed and restore markers) and pops a restore marker over `spec_scs::rs_view`. Spec and proof only, so `bt_census` and golden.txt are unchanged. Part b (with the read-set bridge's part c, JIT-UTF-scsb) makes the bridge take programs with non-atomic lookarounds and with scan_substrings; the native route takes non-atomic lookaheads since BT-napl-u (c), and UTF scan_substrings since the BT-scs-u route |
| BT-scs-u (b), scan_substring templates under the bail class | btscs's ways say where they land (`btscs::scs_nx`; the restore and mark resumes; btnaplg's group end) and keep the read set from `btutf_scs`'s converse facts (`lemma_scs_reads`, `lemma_gend_reads`, `lemma_scs_mark_back`, part a's `lemma_back_markers`) (JIT-LOOK-scsu); `scs_adm` drops `!p.utf` and `!l.bail` (under the bail class every group start is a lookahead), and `own_s`, `scs_lay_ok`, `scs_mark` and `btnapl::end_ok_n` admit the bail class. Spec and proof only: btvalidate builds no layout with both and the route refuses UTF scan_substring until the BT-scs-u route, so `bt_census` and golden.txt are unchanged |
| BT-napl-u (b), non-atomic lookahead templates under the bail class | btnapl's ways at a non-atomic lookahead's `LookStart`, a `LookEnd` and an `AtomicEnd` say where they land (`btnapl::napl_nx`, `napl_falls`), as does `lemma_napl_resume`, and keep the read set from `btutf_scs`'s converse facts (`lemma_napl_reads`, part b's `lemma_gend_reads`, `lemma_napl_mark_back`, part a's `lemma_back_markers`) (JIT-LOOK-naplu): `lemma_napl_step` and `lemma_napl_resume` ensure `l.bail ==> way_reads`; `start_ok_n` admits a lookahead's start under the bail class (a lookbehind's walk back reads units) and `end_ok_n` drops its bail conjunct. Spec and proof only: `bt_code_u`'s `l.napl ==> !p.utf` and btvalidate's `napl0` keep the route closed (part c, after the read-set bridge), so `bt_census` and golden.txt are unchanged |
| BT-napl-u (c), the route | UTF non-atomic lookaheads (`(*napla:`, `(?*`; `spec_napl::look_n_at`, which takes no lookbehind in UTF mode) in native code, with the bail class, in a program with no verb of any kind and no recursion (JIT-LOOK-naplu, statements 6 to 10; the templates are part b, the bridge `btutf_scsb::nsl_ok`): `vm::bt::utf_looks` gains the arm `look_n_at && no_verb_any && no_recurse` (`utf_looks_x` with `btnapl::look_n_x`), and `scan_napl` and `bt_scan` drop their `p.utf` refusals. `btsim::bt_code_u`'s napl clause and its mirrors (`btemit::laid`, btvalidate's `layout_base`, `layout_x`, `layout_e`) swap `!p.utf` for `(l.scs ==> !p.utf) && spec_napl::napl_u(p)` (every UTF lookbehind one the mode reads alike: `lemma_napl_u_same`, `lemma_napl_u_nonutf`), and `napl0` asks `btnapl::napl_u_x`; `lemma_code_nonutf_v`, `lemma_tmpl_nonutf` (split in `_g` and `_b`) and `lemma_inst_nonutf_g` carry napl layouts to `nonutf(p)`. `btutf_napl::lemma_utf_okn` gives `cv_okn_n` and `has_nsl(nonutf(p))`, and btcall's UTF dispatch, `lemma_attempt_cv` and `lemma_verb_answers_u` take that disjunct through `spec::lemma_run_cs_nv` and `btutf::lemma_run_view_cv` over the empty stack; the emitter's postcondition and `BtEncoded`'s invariant are unchanged. `bt_census`: the UTF twin of testinput1 and 2 from 687 native to 693; testinput1, 2, 4 and 5 unchanged; golden.txt unchanged |
| BT-scs-u, the route | UTF scan_substrings (`spec_scs::scs_at`) in native code, with the bail class, in a program with no verb of any kind, no recursion and every positive group lookaround a lookahead (a lookbehind too since BT-scs-lbg-u) (JIT-LOOK-scsu, "The route"; the templates are part b, the bridge `btutf_scsc::scs_ok`): new `spec_scs::scs_u(p)` (opaque; in UTF mode `no_verb_any` and every positive `look_g_at` start `ahead_inst`), `lemma_scs_u_nonutf` (with `napl_u`, `scs_prog` carries to `nonutf(p)`), and `btscs::scs_u_x` (`r == scs_u(*p)`); `scs_prog_x` and `scs_x` drop `p.utf` for `scs_u_x` and `btnapl::napl_u_x` and ensure `scs_prog && scs_u && napl_u`. `vm::bt::utf_looks` gains the arm `scs_at && no_verb_any && no_recurse` (`utf_looks_x` with `btscs::scs_at_x`), and `scan_scs` drops its `p.utf` refusal. `btsim::bt_code_u`'s `l.scs ==> !p.utf` is `l.scs ==> scs_u(p)`, and so are its mirrors (`btemit::laid`, btvalidate's `layout_base`, `layout_x`, `layout_e`); `layout_base` takes a scan_substring with the bail class in UTF mode (`!bail \|\| p.utf`). `lemma_code_nonutf` carries a scs layout to `nonutf(p)` through `btscs::lemma_scs_verbs`, the new spinoff `lemma_code_nonutf_vs` (`btscs::lemma_scs_u_prog`, `lemma_scs_adm_nonutf`) and `lemma_tmpl_nonutf_s` (the template reads the scan_substring's groups only); `lemma_scs_noutf` is retired. `btutf_napl::lemma_utf_oks` gives `cv_okn` and `has_nsl(nonutf(p))`, and btcall's UTF dispatch (`lemma_scs_u_vlb`, `lemma_anchors_u`), `lemma_attempt_cv` and `lemma_verb_answers_u` take it through `btutf_scsc::scs_ok` over the whole view and the empty stack; the emitter's postcondition and `BtEncoded`'s invariant are unchanged. `bt_census`: the UTF twin of testinput1 and 2 from 694 native to 710 (`[A-Z]{3}([A-Z]++)#(*scs:(1)(?<=BC)XY)#` gets code too, but the census labels it Look1); testinput1, 2, 4 and 5 unchanged; golden.txt unchanged |
| BT-scs-lbg-u | UTF positive group lookbehinds in, around or beside a scan_substring in native code, with the bail class, beside what the BT-scs-u route takes (JIT-LOOK-scs-lbg): `spec_scs::scs_u` is `no_verb_any` in UTF mode (`btscs::scs_u_x` drops its lookbehind refusal), and `btscs::scs_adm`, `scs_adm0` drop "with the bail class, every group start a lookahead's", so `btscs::x1_grp` is `g_start`. The wide guard keeps x1 (`btlookn::lemma_wguard_run`, from `btlook::creach`'s facts), and so does every group `LookStart` under the bail class (`btgroup::lemma_behind_step_w`, `lemma_behind_step`, `lemma_group_step`); `btscs::lemma_nf8_g` takes the guard's facts (`btcert::gwide_f`, `lemma_nf8_lunits`). No template, layout or VM change: the group lookbehind's walk back already stops at `B_FLOOR`, the view's floor, which is the VM's `m.floor` and libpcre2's UTF check floor; `layout_base` drops a `scs_u` reveal no clause reads now. `bt_census`: the UTF twin of testinput1 and 2 from 720 native to 723; testinput1, 2, 4 and 5 unchanged; golden.txt unchanged |
| BT-napl-u (d), N-lb-0 | UTF non-atomic lookbehinds of length 0 (`(*naplb:)`, `(?<*)`) in native code, with the bail class, beside what part c takes (JIT-LOOK-naplu, statements 11 to 14): `spec_napl::look_n_at`'s lookbehind arm is `min == max && (!prog.utf \|\| max == 0)` (`btnapl::look_n_x`), and `spec_napl::napl_u` admits such a lookbehind in UTF mode (`napl_u_x`), so `utf_looks`, `bt_scan` and `napl0` take it with no admission line changed. The VM relation's `napl_started` conjuncts (`assert::look_behind`, `assert_split::behind_open`, `behind_short`, `lemma_behind_open_end`) hold in UTF mode at length 0, where the walk back is `back_from(.., 0) == (pos, 0)`. No new template: the start is the non-UTF one (a move back of 0); `btnapl::start_ok_n` admits it under the bail class, `lemma_bstart_step` ensures `l.bail ==> max == 0` and the read set (`way_reads`), through `lemma_napl_nx_reads` and `btutf_scs::lemma_napl_reads`, whose premise takes a length-0 lookbehind (`btutfg::grp_back` is vacuous there). `bt_census`: the UTF twin of testinput1 and 2 from 723 native (and 51 with memo points) to 724, refused 52 to 51 (`(*naplb:)+`); testinput1, 2, 4 and 5 unchanged; golden.txt unchanged. Lookbehinds of other lengths in UTF mode stay on the VM (part d's second slice) |
| BT-napl-u (d), N-lb-w | UTF non-atomic lookbehinds of lengths 1 to 32 in native code, with the bail class (JIT-LOOK-naplu, statements 15 to 18): `look_n_at`'s lookbehind arm is `min == max && spec_lbu::behind_ok(prog, max)`, and `napl_step`'s UTF arm walks back characters (`spec_lbu::behind_u`), with `assert::napl_started`'s UTF arm `spec_napl::napl_u_started`. No new template: the start under the bail class is `btsim::gwide_insns` (the check, the wide guard, the push, the move), whose guard bails (`B3`) at a unit at or above 0x80 among those walked back; `lemma_bstart_chk` runs it, and the bridge (`btutf_scsb::lemma_okn_napl_same`) turns `behind_u` into the units step over `btutfg::grp_back`. `bt_census`: the UTF twin from 724 native (51 with memo points) to 726, refused 51 to 49 (`(*naplb:(.)..\|(.)...)(\1\|\2)`, `(?<*(.)..\|(.)...)(\1\|\2)`); testinput1, 2, 4 and 5 unchanged. Over 32 characters stays on the VM |
| BT-look-verb-u, unnamed cutting verbs beside UTF lookarounds | UTF non-atomic lookarounds and scan_substrings beside unnamed `(*COMMIT)`, `(*PRUNE)` and `(*SKIP)` in native code, with the bail class (JIT-LOOK-naplu, statements 19 to 22; JIT-LOOK-scsu, part e): new `spec_scs::verbs_cps_only` (every verb an unnamed C/P/S one at which `spec::rv_free` holds; `verbs_cps_only_x`) replaces `spec_vlb::no_verb_any` in `utf_looks`' napl and scs arms and in `scs_u` (the vlb arm keeps it). The bridge's premise `btutf_scsb::cv_okn` admits such a verb, and the new `btutf_verbn` gives the verb arms: the run arms push its choice point alike in both modes, and the back arms end the attempt alike, since with no recursion its boundary is -1 over every stack (`spec::lemma_rv_vb`), whatever the verbs' contexts. No template, layout or emitter change. `bt_census`: the UTF twin of testinput1 and 2 from 726 native (51 with memo points) to 732, refused 49 to 43; testinput1, 2, 4 and 5 unchanged; golden.txt unchanged. `(*THEN)`, `(*MARK)`, named verbs and `(*ACCEPT)` beside them stay on the VM |
| BT-propw (S2a) | A lone UTF `\p{..}` or `\P{..}` decodes wide characters in native code through the wide view (JIT-UTF-propw, statements 7 to 11): the view takes a lone `Prop`, not a repeat's item nor a lookaround's body, as `PropWide` (`spec_wview::propw_item`, `wview_inst`; `btwide::wview_parts`), and `linear/native/btpropw.rs`'s template steps it: past the window's end to the backtrack routine; a unit below 0x80 by its class set (the class map separates the property's ASCII units: `btsim::tests_ok`, `unit_ok`'s `u < 0x80 && prop_char`); a unit at or above 0x80 by a trie of compares over the UTF-8 forms of the property's code points, built from its ranges (the process cache `class::cached_ranges` where it states them exactly, else `class::build_prop`, else a scan of `has_property`) with each prefix decided as all, none or mixed by the code points its completions can reach, and six shared tails that check the remaining continuation units and move. Every branch is forward and it never bails, so with the bail class its read set asks nothing of it (`btutf::item_reads_n`). It answers `char_at_spec(s, true, pos)`, the VM's UTF read, on malformed subjects too (surrogate forms included). JS3' (`lemma_walk`, `lemma_pv`, `lemma_wide_run`, `lemma_pw_run`, `lemma_pw_at_step`, `lemma_body_pw`), JS1/JS2 (`lemma_pw_cert`), JS7 (compare immediates 0x80 to 0xF4, `templates::wide_unit`; `templates` unchanged), the flags rule and the builder (`pw_b`), with layer 1's arms; x86-64 from the same operations. Only without `PCRE2_MATCH_INVALID_UTF` (`ref_ok_u`, `anchors_ok`, `vm::bt::utf_looks_x`), where no view is built anyway. Words: `\p{Nd}` 1336, `\pN` 2283, `\pL` 6448, `\p{Xwd}` 7904 for the wide test. A greedy or lazy repeat of a `\p` keeps the VM; a possessive one is S2b's (next row). The shipped route takes a lone `\p` beside a backreference (`(.)\pL\1`, `( )\p{Nd}\1`; the C API's `jit::a_lone_property_runs_native_code_through_the_view`). The trie builder's recursion (`node_b`, `child_b`) is bounded by the prefix length (RN1). `bt_census` (base 26b99283): unchanged (the testinput rows' UTF `\p` are repeated, as the possessive `\p{Nd}*+` forms, which are S2b's, or run on the linear engine); golden.txt unchanged |
| BT-propw (S2b) | A possessive repeat of a UTF `\p{..}` or `\P{..}` in native code through the wide view (JIT-UTF-propw, statements 12 to 15): the view takes a possessive `RepeatOne`'s `\p` as `PropWide` too (`spec_wview::propw_item`, `btwide::wview_parts`; statement 5's equivalence already covered a repeat's item), and `linear/native/btpropwr.rs`'s template is `rep_start`'s possessive run: `ldr x14, [d]` (the minimum), a loop of S2a's item failing to the backtrack routine, `ldr x14, [d + 1]` (`rep_data`'s `Lazy` figure, the counts past the minimum, as BT-R-rep's), a loop whose item fails forward to the run's end, then `b` on; each loop is `cbz x14, out; subs w8, #1; b.lo bail; <item>; sub x14, x14, #1; b head` (`2 * pw_len + 13` words). x14 counts, as the item writes x2, x9, x15 only. Each iteration charges one call of the credit, so S2a's item certificate holds unchanged in the loop and every back edge is paid (JS2); where the VM's step takes the whole run as one, the code can bail earlier under a low credit, and the VM then runs the attempt (3.6). JS3' (`lemma_pwr_loop_run`, `lemma_pwr_take`, `lemma_pw_rep_go` from `btrep::lemma_rep_head`, the reads by `btutf::pwrep_free`), JS1/JS2 (`lemma_pwr_cert`), JS7 (`lemma_pwr_lowered`), the flags rule (`lemma_pwr_flags`) and the builder (`pwr_b`); x86-64 from the same operations. A greedy or lazy repeat of a `\p`, a one-step lookaround's body, `PCRE2_MATCH_INVALID_UTF` and scan_substring layouts (`btscs`, outside UTF mode only) keep the VM. The item's own template after the repeat's is never reached. `bt_census` (base 151e987a): testinput4 native 49 to 53, refused 19 to 15 (`\p{Nd}*+(..)`, `(...)`, `(....)`, `^\pN{3,}+(.)`), testinput1, 2 and 5 unchanged; golden.txt unchanged. The C API's `jit::a_possessive_property_repeat_runs_native_code_through_the_view` |
| VS-refc, a backreference with its own case options in the state model | `Inst::BackrefCaseless { group, extra }` (an inline `(?r)`/`(?-r)` reference) in the state model (JIT-UTF-refc, step 1): `spec::ref_next_c` steps it by `spec_refc::refc_end_c`, the reference's step under `CaseOpts::spec_from_extra(extra)` alone, as the VM's `assert::backref(m, group, Some(CaseOpts::from_extra(extra)))` runs it; `assert::backref`'s postcondition is stated over `spec_refc::ref_end_o` for any admitted options, so `assert::step` ensures `groups::ref_done` for it. Spec and proof only: `vm::bt::scan_local` still refuses it, so no program changes route; `bt_census` labels it apart from a caseless `Backref` (testinput5's `(.) (?r:\1)` now refused under `BackrefCaseless`, stateless 2 to 1), golden.txt unchanged |
| BT-link S3 | A called group's end reads the call link (JIT-BT-link, S3; section 3.5): `btrecurse::end_insns` loads the link word with S1's bounds and alignment checks (`link_insns`, 11 words), goes on past the end with no open call or with one into another group (the compare tree over the group's calls' sites), and otherwise pushes the return's mark, loads the link again and returns, putting the link back from the call frame's aux word (`ret_insns`); no scan and no repush, so the end costs the same at any depth. JS3' (`btrecrun::lemma_link_run`, `lemma_end_step`), JS1 and JS2 (`btreccert::link_f`, `lemma_link_cert`), the flags rule (`btemit::flags::lemma_rlink`) and JS7; no new form, operand or fact. The route: `btchain::rec_end_once` asks only recursion conditions and `end_reentry_free` is gone. The census moves 10 programs to native code (testinput1 480 to 488, testinput2 239 to 241); golden.txt changes 151 `bt` lines, all with recursion. Not yet: the recursion condition's scan (S4) |
| BT-vlb-u (a, b, d), the guarded UTF variable-length lookbehind | A UTF variable-length lookbehind's `LookStart` and `LookEnd` with the bail class (JIT-LOOK-vlbu): `btvlbu::vguard_insns` (the unit at the position and the `max` units before it, each below 0x80, else the bail class's exit; too few units to the stub) runs before `btvlb::vstart_insns` (`btvlbu::vstartu_insns`); the certificate (JS1, JS2), the flags rule, JS7 and the guard's run are proved, and JS3' for the `LookStart`, the `LookEnd`, a retry's and the mark's resumes with `l.bail ==> way_reads(..)` over part c's read set (`spec_vlbu::vlb_window`, `btvlbu::lemma_vguard_window`, `vlb_nx`, `retry_nx`). `btvlb::v_ok` admits the bail class and UTF mode with `max <= LOOKN_MAX` and a guard of at most 0x800 words. Proof and layout only: `vm::bt::bt_scan` and `utf_looks` still refuse these lookbehinds (BT-vlb-u part e), so `bt_census` and golden.txt are unchanged |
| BT-link S4 | A recursion condition reads the call link (JIT-BT-link, S4; section 3.5): `btsim::condr_insns` is the link load (`btrecurse::link_insns`, with no open call going to the "no" branch), the compare tree over the calls into the condition's group or list, and a `b` for no site found, past the `Cond` for `(?(R)` and to the "no" branch otherwise, `12 + 2m` words; no scan, no repush, no x15. JS3' (`btcondr::lemma_condr_step` from `btrecrun::lemma_link_run`), JS1 and JS2 (`btcondr::condr_f`, `lemma_condr_cert` from `btreccert::lemma_link_cert` and `lemma_ctree_gc`), the flags rule (`btemit::flags::lemma_condr_flags` from `lemma_rlink`) and JS7 (`lemma_condr_lowered`); `btsim::condr_ok` asks `l.rec`; no new form, operand or fact. The route: `btchain::rec_end_once` and `condr_reentry_free` are gone, with `resumes_x` and `condr_x`. The census moves 3 programs to native code (testinput1 488 to 491, `Recurse+cut` 3 to 0); golden.txt changes 12 `bt` lines, the programs with a recursion condition |
| BT-vlb-u (e), the route | A UTF variable-length lookbehind of at most `btlookn::LOOKN_MAX` characters (`spec_vlb::look_v_at`) in native code, with the bail class, in a program with no verb of any kind and no recursion (JIT-UTF-vlbu-e; the guarded `vstart` and its reads are parts a, b and d, JIT-LOOK-vlbu, the bridge part c): `vm::bt::utf_looks` admits it (`utf_looks_x` checks it with `no_verb_any_x`, `no_rec_x` and `btvlb::look_v_x`), and `bt_scan` no longer refuses UTF mode beside one. Proof: `btutf::lemma_utf_okw` (such a program is one of `anchors_okc` with no such lookbehind, and with one has no verb and no recursion), `lemma_cv_okl_norec` on `cv_okv`, and `btcall::lemma_bt_native_is`, `lemma_attempt_cv` and `lemma_verb_answers_u` on `cv_okr` or `cv_okv`; the emitter's postcondition and `BtEncoded`'s invariant are unchanged. `bt_census`: testinput4 50 to 53 native, testinput5 54 to 55; golden.txt gains four `bt` lines. A condition whose assertion is such a lookbehind stays on the VM |
| BT-skipname | `(*SKIP:NAME)` in native code (JIT1-bt-skipname; docs/design-verbs.md 3.3): `spec_csm::vm_run_csm` and `vm_back_csm` step a named `(*SKIP)`, which on backtracking searches the frames below it for the newest `(*MARK)` of its name and ends the attempt as `Skip` at that mark's position when it finds one; finding none, the run says nothing and the code bails (`spec_csm::sk_csm`, `ctx_skips`); `btvalidate::layout` gives such a verb a site and the data word `0x8000_0000_0000_0003`, and its resume template (`btskipn::skipn_res_insns`, 15 + 2m words for m sites of its name, m at least 1: `skipn_ok` refuses a name no `(*MARK)` of the layout has, `btskipn::skip_marked`, as every backtrack into it would bail and the VM run the attempt again) walks the frames down, compares each frame's site with the name's sites, and on a find ends through `vend_insns` with the found frame's position in `B_END`, bailing when that position is past the subject (`sguard_insns`); JS3' (`lemma_skipn_step`, `lemma_skipn_search`, `lemma_skipn_end`), the certificate (`lemma_skipn_res_cert`), the flags and JS7 (`lemma_skipn_flags`, `lemma_skipn_lowered`) take it, and `btscope::moves_on` gives it a context. The route: `vm::bt::bt_scan` takes a `(*SKIP:NAME)` beside a mark-setting verb, outside UTF mode, with no lookaround (and, as for a mark, no recursion or `(*ACCEPT)`), its program `spec_skw::sk_wt`'s (`spec::specified_sk` without `one_skip_name`, which no native answer depends on, a not-found search bailing); `mark_route` asks `sk_csm`; `witness::mark_wt` is over `sk_wt` (`lemma_back_m_skip`, `spec_skw::lemma_stack_inert`); `native_attempt` declines an attempt with `skip_ignore` set. `bt_census` (base 8949dc28): testinput1 467 to 478 native, testinput2 229 to 230 (`((*MARK:A))++a(*SKIP:B)b`); `aaaaa(*SKIP:N)(*PRUNE)b\|a+c` (no mark-setting verb) and `a(?=.(*:X))(*SKIP:X)(*F)\|(.)` (a lookaround) keep the VM; golden.txt gains the 12 programs' bt lines, no line moves. The empty-site refusal puts three back on the VM, testinput1 by 2 (`aaaaa(*:n)(*PRUNE:m)(*SKIP:m)m\|a+`, `aaa(*PRUNE:A)a(*SKIP:A)b\|a+c`: a `(*SKIP:NAME)` seeks only `(*MARK)`'s names) and testinput2 by 1 (`((*MARK:A))++a(*SKIP:B)b`), and drops their 3 bt lines. A not-found search over a non-empty site set still bails and the VM runs the attempt again; `vm::bt::note_skip` profiles a `(*SKIP:NAME)` program's native runs and turns its code off for the life of the code when more than one in two of a window of 64 bailed (status 2), so `a(?>(*:X))(*SKIP:X)(*F)\|(.)` goes from +34% to -27% against main; no answer changes and no program moves |
| BT-refc, a backreference with its own case options in native code | A UTF `BackrefCaseless` outside UCP gets native code through the wide view (JIT-UTF-refc, BT-refc, steps 2 to 4): the view's `BackrefWide` gains the additive field `extra`, the option bits it compares under (the program's over a caseless `Backref`, the reference's own over a `BackrefCaseless`; `btwide::wview_parts`, `spec_wview::refw_extra`), and `spec_wview::refw_end_c` walks under them. `btrefw::lemma_refw_walk` holds under `CASELESS_RESTRICT` (an ASCII pair compares by the tables there too; the existing bail at `K`, `k`, `S`, `s` against a wide subject character covers the pairs it parts; a key loses nothing, `lemma_restrict_wkey`), so `btutf::refu_ascii_t` drops its `CASELESS_RESTRICT` clause; the compare's Turkish form is the instruction's (`tk_of(p, k)`). `vm::bt::scan_local`'s `scan_refc` takes the reference in UTF mode outside UCP and `btwide::tk_ref_x` routes the program to its view. The bail is kept under `CASELESS_RESTRICT` (the VM answers those attempts), so the words are BT-ref-tk's for every options value. `bt_census` (base bb87622b): testinput5 native 55 to 56, refused 16 to 15 (`(.) (?r:\1)`), testinput1, 2 and 4 unchanged; golden.txt unchanged |
| BT-propc, a one-property class through the wide view | In UTF mode a class with no ranges and exactly one property item, every bitmap member of which passes the item, is that item, negated where the class is (JIT-UTF-propc): `spec_propw::propc_ok`, `propc_of` (`PropWide { prop, negated: item.negated != class.negated }`), `lemma_propc_member` (its members are the `PropWide`'s), `lemma_propc_utf` and `lemma_take_propc` (in UTF mode it steps, gives back and runs as the `PropWide`), as upstream compiles `[\p{X}]` and `[^\p{X}]` to `OP_PROP` and `OP_NOTPROP`. `spec_propw::propw_at` takes the class as its second case (`propc_at`), so every site of `spec_wview` that admits or steps a `propw_at` instruction takes it unchanged, and `lemma_propw_step` and `lemma_rep_propw` case on the instruction. The view takes such a class where it takes a `Prop` (lone, or a possessive repeat's item, never a lookaround's body: `spec_wview::propc_item`, `wview_inst`), `btwide::wview_parts`' `Class` arm, deciding `propc_ok` with `btwide::propc_x` (the 256 bits by `Class::bit` and the VM's `prop_holds`, through `btprop::prop_unit_x`). BT-propw's template, possessive repeat and proofs serve it unchanged; no emitter, checker or capi change. The route is unchanged too: a class that passes no unit reaches the view through `vm::bt::any_no_unit_x`, one with a member below 256 only in a program the view already takes (`btwide::has_wide_x`). `[^\p{Any}]` (a negated range over every code point above 255 and no item) is BT-propc-none's. `bt_census` (base 856e63d1): testinput4 native 59 to 60, refused 16 to 15 (`[\p{bidicontrol}]++`), testinput1, 2 and 5 unchanged; golden.txt unchanged |
| BT-propc-none, a UTF class that matches no character | In UTF mode a class with no item, negated, whose ranges are exactly `[(256, 0x10FFFF)]` and whose bitmap is full (`spec_propw::propc_none`; the compiler's `[^\p{Any}]` and `[^\x{0}-\x{10ffff}]`) is `\P{Any}`, `PropWide { Property { kind: Any, value: 0 }, negated: true }` (JIT-UTF-propc statements 8 and 9). `propc_ok` is now `propc_one` (BT-propc's form) or `propc_none`, and `propc_of` gives `\P{Any}` for a class with no item. The two differ only above 0x10FFFF, where the class passes, so `lemma_propc_member` holds for every `x <= 0x10FFFF`, and `lemma_propc_utf` and `lemma_take_propc` (now over `Program<u8>`) add the decode bound `lemma_utf8_char_max`: a UTF-8 read (`char_at_spec(s, true, pos)`) is at most 0x10FFFF, a well-formed character by vstd's `valid_first_scalar`, an unchecked one a surrogate. `btwide::propc_x` gains a second branch (the polarity, the range and the 256 bits). BT-propw's template, possessive repeat and proofs serve it unchanged; no emitter, checker, capi or route change (the class passes no unit, so `vm::bt::any_no_unit_x` sends its program to the view). `bt_census` (base 59f5dcf3): testinput4 native 62 to 63, refused 13 to 12 (`[^\p{Any}]*+x`), testinput1, 2 and 5 unchanged; golden.txt unchanged |
| BT-crlf, `.` under `(*CRLF)` | `.` (`AnyNotNewline`) under `NEWLINE_CRLF` outside UTF mode in native code (JIT-LOOK-crlf): `linear/native/btcrlf.rs`'s template (14 words, `crlf_insns`) is the cursor test to the backtrack routine, a load of the unit, at a CR a second cursor test on `pos + 1` in x15 (`add x15, x2, #1; cmp x15, x1`) and a load of the unit there, to the backtrack routine at an LF, then `btwide::adv_insns` of one unit; a lone CR, a CR at the end and a lone LF are consumed, as `local_item_spec`'s arm (`newline_at_spec` is the pair). JS3' (`lemma_crlf_run`, `lemma_vm_crlf`, `lemma_body_crlf`, which keeps `btscs::x1_kept`), JS1/JS2 (`lemma_crlf_cert`), JS7 (immediates 0x0D, 0x0A: `templates` unchanged), the flags rule, `nf8` and the builder (`crlf_b`), with layer 1's arms (`btsim::body_insns`, `inst_ok`: `crlf_ok`, no bail class and not a one-step lookaround's body; `btcert::body_f`; `btnative::lemma_head_step`; `btlowered`; `btemit::flags`; `btvalidate`'s `tmpl_b`, `inst_ok_x`, `inst_ok_e`, `plan`, `tmpl_len`); x86-64 from the same operations; no new form, operand or checker fact. A repeat of `.`, `(*ANYCRLF)` and `(*ANY)` keep the VM. `bt_census` (base 22882517): testinput2 native 243 to 244, refused 27 to 26 (`(*CRLF)a.b`, the encoder's row gone); testinput1, 4 and 5 unchanged; golden.txt gains its `bt` line. The code of a stateless program like `(*CRLF)a.b` serves only the native searches, which the driver's CRLF advance keeps off (3.7); a program with captures runs it per attempt (the C API's `jit::a_crlf_dot_runs_native_code`) |
| BT-callout-rec, callout points beside recursion | A callout point outside UTF mode in a program with recursion gets native code, with no callout function (JIT-LOOK-corec): VS-callout-c drops `spec::co_inst`'s `no_recurse` conjunct, so `specified_cv` admits it beside recursion (the machine's callout step with no function changes nothing, `callout::co_stepped`, so `exec::rec_ok` is kept; no proof needed more), and `vm::bt::bt_scan` drops its `co && rec` refusal. The template is BT-callout-nop's empty one inside and outside a called group; no layer 1 file changes, and no new form, operand, checker fact or theorem kind. With a callout function the call runs the matcher (JS8, unchanged). UTF callout points beside recursion stay on the VM. `bt_census` (base e9ec350d): testinput2 native 244 to 246, refused 26 to 24 (the `Callout` row gone); testinput1, 4 and 5 unchanged; golden.txt unchanged (BT-callout-nop already listed both programs' `bt` lines) |
| BT-callout-u, callout points in UTF mode | A callout point in a UTF program with no recursion gets native code with the bail class (JIT1-bt-callout, "BT-callout-u"): the template is still empty and reads no unit, so `btsim::inst_ok`'s Callout arm (and `btvalidate::co_inst_ok_x`) drops "no bail class"; the read-set bridge over `vm_run_cv` admits it (`btutf::cv_okl`, `cv_okw`), `btutf::reads_ascii` gains its arm (the reads of the next instruction, as a `Jump`'s), and `lemma_reads_ctl`, `lemma_run_view_cv` and `lemma_cv_ends` take it as a `Jump` to `pc + 1`; `btnative::lemma_run`'s no-step callout keeps the read set. `vm::bt::utf_looks` and `utf_looks_x` ask `Callout ==> no_recurse` (as for a script run), and `scan_co` takes it in either mode. No template, form, operand, checker fact or `vm/spec.rs` change. With a callout function the call runs the matcher (JS8), as outside UTF mode. `bt_census` (base 856e63d1): testinput1, 2 and 4 unchanged; testinput1 and 2 recompiled with UTF: native 668 to 685, refused 107 to 90 (`a(?C)b`, `^a(b)c(?C1)def`, ``(?:a(?C`code`)){3}X``, `(a(?C1)(b)(c)d)+`, `^(?!A(?C1)B)C`, `(?<=((?C)0))`, `^((\1+)(?C)\|\d)+133X$`, ... 17 programs, 16 distinct). With BT-X in (base e9ec350d), testinput5 native 61 to 62 (`^(?:(\X)(?C))+$`), and golden.txt gains its row `bt testinput5:2038`. `bttests::callout_u_code_answers_as_the_vm` also runs `a(?C1)[^x]b` under `UTF \| MATCH_INVALID_UTF` on subjects with malformed units. A UTF program's callout point beside recursion stayed on the VM until BT-callout-ur (next row) |
| BT-callout-ur, callout points beside recursion in UTF mode | A callout point in a UTF program with recursion gets native code with the bail class (JIT1-bt-callout, "BT-callout-ur"): `btutf_rec::cv_okr` (the read-set bridge beside recursion) admits it, as BT-verbs-ur admitted verbs, and `lemma_run_view_cvr` takes it as a `Jump` to `pc + 1` (no unit read, the same step in either mode); `btcall`'s UTF route no longer asks `Callout ==> no_recurse` (`lemma_utf_cvr`'s premise, the `cv_okr \|\| cv_okv` bundle), and neither do `vm::bt::utf_looks` and `utf_looks_x`. No template, form, operand, checker fact or `vm/spec.rs` change: BT-callout-nop's empty template beside BT-u-rec's. With a callout function the call runs the matcher (JS8). `bt_census` (base 41a7f69f): testinput1, 2, 4 and 5 unchanged; the UTF twin of testinput1 and 2: native 685 to 687, refused 90 to 88, the `Callout` row's 2 programs (`(?1)(?C1)((a)(?C2)){0}`, `(?:(?1)(?C1)x\|ab(?C2))((a)){0}`); golden.txt unchanged |
| BT-skipname-ign | a `(*SKIP:NAME)` with no `(*MARK)` of its name in native code (JIT1-bt-skipname-ign; docs/design-verbs.md 2.5): `spec_csm::vm_back_csm`'s named-SKIP arm steps a search that finds nothing on below the frame where every `(*SKIP:NAME)` names one mark (`spec::one_skip_name`), as `spec::vm_back_cm` does over the stack made inert (`vm::spec_csn::lemma_inert_back`, `lemma_skip_inert_eq`'s argument), so `lemma_run_csm_start` holds as before; `btskipn::skipn_ok` takes an empty site set in such a program (`one_name_x`), and `skipn_res_insns` is then `skipi_insns`, a charge and a branch to the backtrack routine, 3 words (a marker's resume), with JS3' (`lemma_skipi_resume`, `lemma_skipi_back`, `lemma_skip_none`), the certificate (`lemma_skipi_cert`), the flags (`lemma_skipi_flags`) and JS7 (`lemma_skipn_lowered`); a non-empty set that finds nothing still bails. `native_attempt` runs native code at `skip_ignore` 0 as before (with one name and no mark of it, ignoring by count and after the search agree), and `attempt_in` declines an attempt upstream never re-runs (`no_rerun`: anchored, or `PCRE2_FIRSTLINE` at a newline) when the code may have an ignore template (`Bt::skipn`, found once by `btskipn::ign_x` from the plan's layout when the code is built: some `(*SKIP:NAME)` with no site of a `(*MARK)` of the very same name), where a search that finds nothing ends the attempt with no match; its postcondition says every `(*SKIP:NAME)` of a program it answers such an attempt for has a `(*MARK)` of its name (`btskipn::skips_named_marks`, whose code has no ignore template, `lemma_named_no_ign`), so a BT-skipname program keeps native code there. A program with an unnamed `(*SKIP)` takes no ignore template (`btskipn::no_plain_skip`): the VM carries its ignore count past that forward skip into the next attempt, and native code keeps none. `bt_census` (base 9a16a337): testinput1 500 to 502 native (`aaaaa(*:n)(*PRUNE:m)(*SKIP:m)m\|a+`, `aaa(*PRUNE:A)a(*SKIP:A)b\|a+c`), testinput2 241 to 242 (`((*MARK:A))++a(*SKIP:B)b`); `aaaaa(*SKIP:N)(*PRUNE)b\|a+c` (no mark-setting verb) keeps the VM; golden.txt gains the 3 programs' bt lines, no line moves |
| BT-skipname-nomark | a `(*SKIP:NAME)` in a program with no mark-setting verb in native code (JIT1-bt-skipname-ign statement 10): such a program runs on the mark route, whose split reads `btskipn::mk(p)` (`!no_mark(p) \|\| !no_skip_name(p)`) where it read `!no_mark(p)` (`vm::bt::Bt`'s `marks`, `bt_scan`, `attempt_in`, `btnative::lemma_search`, `btcall::bt_searched`, `vm::exec`'s route branches); `btvalidate::layout_base` lays out the mark's words for it, `bt_covered` and `btscope::ctx_of` map it, and `skipn_ok` drops `!no_mark` (`skipn_ok_x` drops its `has_mark_x` test). Its site sets are empty, so the verb takes the ignore template and `Bt::skipn` gives its anchored attempts to the VM. Build-time flags only: every program already emitted keeps its words and bytes (the census hash compare). `bt_census` (base 3e22b2c64): testinput1 503 to 504 native, refused 2 to 1 (`aaaaa(*SKIP:N)(*PRUNE)b\|a+c`); golden.txt gains its bt line, no line moves |
| BT-look1-dot | a one-step UTF lookahead whose body is `.` (`(?=.)`, `(?!.)`, with DOTALL or without) in native code (JIT-UTF-look1dot): a lookahead reads only whether its body matches, which its unit decides; `btutf::look_body_reads` asks that unit below 0x80, which the body's unit test already checks under the bail class, and `btutf::lemma_dot_matches` gives the same answer in either mode, under the lazy cut too (`btcut::lemma_dot_cut`); `btsim::inst_ok` and `btutf::look1_utf_at` refuse `.` only in a lookbehind. No template, form, operand or checker theorem change; `golden.txt` unchanged. UTF twin census: 7 of the 9 `Look1` programs get native code. Not yet: a `.` lookbehind in UTF mode, and a `.` lookahead without DOTALL under `(*CRLF)` or `(*ANYCRLF)` (with DOTALL it has code there, as `btsim::item_ok` admits `.` with DOTALL under every newline convention) |
| BT-mark-rec | a `(*MARK:NAME)` beside recursion in native code, outside UTF mode, where every other verb is one `spec::rv_verb` admits and none of BT-mark part 3's exclusions holds (JIT1-bt-mark-rec): a `(*MARK:NAME)` does not cut, and its mark word sits below the call link's, outside what a call saves and a return restores, so a mark set inside a call is kept past its return as `spec::ret_config` keeps it. `btrecurse::rec_cut` excludes `spec::mark_only`; `btsim::mark_lay` and `mark_ok_x` drop their recursion clause (`d0 = V0 + nv + 1 + rk`); JS3' through `spec_csm_rv::lemma_run_csm_rv` (`btcall::lemma_run_csm_start_m`, `rec_verbs_m` from the layout, `btrecurse::lemma_rec_marks`). The route: `bt_scan` refuses a mark beside recursion only with a recursion condition, a `(*SKIP:NAME)` (native since BT-skipname-rec) or a verb `btrecurse::rec_alone_x` refuses. The census moves testinput2:6496 (`(?>this line\s*((?R)|)(*MARK:A))`, testinput2 247 to 248 native, 23 to 22 refused); golden.txt gains its `bt` line; `recurse_code_answers_as_the_vm_over_upstream` 146 to 147 emitted; tests/abi/jit.c `mark_rec` compares `pcre2_get_mark` after `pcre2_jit_match` with the VM's. Not yet: UTF mode, `(*SKIP:NAME)` beside recursion (native since BT-skipname-rec), named cutting verbs beside recursion |
| BT-skipname-rec | a `(*SKIP:NAME)` beside recursion in native code, outside UTF mode, with no lookaround (JIT1-bt-skipname-rec; docs/design-verbs.md 3.3): `spec_csm::vm_back_csm`'s found arm cuts to `verb_boundary` below the mark, the innermost open call below it, whose call fails, or ends the attempt as `Skip` with none open; `btskipn::skipn_res_insns` gains a recursion arm, 44 + 2m words (the charge, `sscanr_insns`, a scan that also bails on a frame whose site is a call's or a return's, the position guard, then BT-recurse-v's cut `btsim::vrec_insns`), with JS3' (`lemma_skipnr_resume`, `lemma_sscanr`, `lemma_skipnr_search`, `lemma_skipnr_cut`), the certificate (`lemma_skipnr_cert`), the flags (`lemma_skipnr_flags`) and JS7 (`lemma_skipnr_lowered`); `skipn_ok` takes the recursion sites' bounds (`rec_bounds`) and keeps the ignore template off beside recursion (`ign_ok` asks `no_recurse`). `btrecurse::rec_cut` excludes `spec::skip_named`, `rec_verbs_m` asks `no_skip_name \|\| no_look` (`btskipn::lemma_skip_no_look`). The route: `bt_scan` takes a `(*SKIP:NAME)` beside recursion (`lemma_scan_skip` with `scan_rec_ok`). The census moves testinput2:3851 (`(?:(a(*MARK:X)a+(*SKIP:X)b)){0}(?:(?1)\|aac)`, testinput2 248 to 249 native, 22 to 21 refused); golden.txt gains its `bt` line, none moves; capi `mark_route_reports_the_match_paths_mark` gains three rows and tests/abi/jit.c `skip_rec` compares them with the VM: a search that meets a call's frame before its mark bails, and the VM runs the attempt again |
| BT-recurse-then | a scoped `(*THEN)` (one in an alternation, with `ThenBranch` markers) beside recursion in native code, outside UTF mode, in a program of `spec_rt::rt_ok` over its context map (VS-recurse-then: every instruction a jump, split, assertion, local or state item, call or group end (`spec_rt::rt_inst`: no lookaround, atomic group, condition, reference or repeat instruction), every call made outside every context, every verb an `rv_verb`, a marker or a scoped `(*THEN)`; JIT1-bt-recurse-then-scoped): `spec_rt::lemma_run_cs_rt_start` gives `vm_run_cs == vm_run_cv` there, and the scoped resume's scan (`bscan_insns`) finds `top_then`, which the simulation now reaches with the call link right: under a recursion layout a verb's frame keeps the link in its word 2 (`btsim::verb_insns`' `lk_ld`; `btlink::lk_fr` takes `Verb`), and the scoped resume reloads it from the frame it cuts to (`verb_res_insns`' `lk_rl`; `btlink::lemma_link_keep_top`). Layouts with no recursion keep their bytes (`rk` is 0). The admission: `btrecurse::rec_adm` (`rec_alone`, or no bail class and `rt_ok`), checked by `recs_ok_x` and `layout_base` (`rt_ok_x`) and by `bt_scan`, which refuses it in UTF mode; `btrecurse::lemma_rec_split` and `lemma_rt_unnamed` carry it to the bridge (`btcall::lemma_end_cv`, `lemma_verb_answers`). The census moves testinput2:5691 (`^(X(*THEN)Y|AB){0}(?1)`, testinput2 249 to 250 native, 21 to 20 refused); golden.txt gains its `bt` line and the 10 programs with a verb beside recursion change (the link's words); `recurse_code_answers_as_the_vm_over_upstream` 148 to 149 emitted; tests/abi/jit.c `then_rec`. Not yet: UTF mode, a scoped `(*THEN)` beside recursion in a program with an instruction `rt_inst` does not take or a call inside a context |
| BT-verbs-mu | mark-setting verbs (`(*MARK:NAME)`, a named `(*COMMIT)` or `(*PRUNE)`) and `(*SKIP:NAME)` in UTF mode in native code, with the bail class (JIT-UTF-mark): a program of `btutf_mark::mark_u` (no lookaround, the instructions `cm_inst` lists, one skip name, no recursion; `btsim::mark_lay`'s bail arm, the opaque `btutf_mark::mark_lay_u`) whose code read only units below 0x80 answers as `spec::vm_run_cm` of the program itself (`btutf_mark::lemma_mark_answers_u`). The route: `utf_looks` takes `btutf_mark::verbs_mu`, `bt_scan` refuses a UTF mark program that is not `mark_u` past its loop, `marks_answered` and `exec::lemma_attempt_ran_cm_wt` ask `cm_ok` in UTF mode, and `witness::mark_wt` asks no lookaround there. An unnamed verb beside a mark in UTF mode stayed on the VM until BT-verbs-mu2. Official census unchanged; the UTF twin census moves 10 Verb programs; golden.txt unchanged |
| BT-verbs-mu2 | an unnamed `(*COMMIT)`, `(*PRUNE)` or `(*SKIP)` beside a mark in UTF mode in native code (JIT-UTF-mark part d): `vm::bt::scan_verb` takes the verbs of `btutf_mark::verbs_um` (`btutf::verbs_ur`'s, or `btutf_mark::verbs_mu`'s), opaque in `scan_flags`, so that the scan's other arms do not weigh it; `scan_acc` walks `btutf::verbs_ur` at its first `(*ACCEPT)`. The native side is BT-verbs-mu's, unchanged. Official census unchanged; the UTF twin census moves 4 Verb programs; golden.txt unchanged |
| BT-verbs-mur | a `(*MARK:NAME)` and a `(*SKIP:NAME)` beside recursion in UTF mode in native code, with the bail class (JIT-UTF-mark parts e and f): `btutf_mark::mark_lay_u` drops `no_recurse` (and `btvalidate::mark_ok_x` its `has_rec_x`), so a `mark_u` program with recursion is laid out as outside UTF mode; `btcall::lemma_bt_native_mark` gives `rec_verbs_m` of the code's program `nonutf(p)` (`btrecurse::lemma_rec_marks`, `btskipn::lemma_skip_no_look`), and `btutf_mark::lemma_mark_answers_u` relates the runs through `btcall::lemma_run_csm_start_m`. A `(*SKIP:NAME)`'s resume beside recursion lands where `spec::skip_next` says (`btskipn::skipr_nx`: the bail exit, the attempt's end, below the choice point where the search found nothing, or below the open call's mark), which `btutf_mark::lemma_reads_skipn_back` carries to the read set; the read sets' not-found arm (`btutf::reads_vback_m`, `btutf_mark::reads_back_cm`) no longer asks `no_recurse`, so the ignore template beside recursion is bridged too. Named cutting verbs beside recursion stay refused (`btrecurse::rec_alone`). Official census unchanged; the UTF twin census moves 2 Verb programs (`(?>this line\s*((?R)\|)(*MARK:A))`, `(?:(a(*MARK:X)a+(*SKIP:X)b)){0}(?:(?1)\|aac)`); golden.txt unchanged |
| BT-skipname-ign-rec | a `(*SKIP:NAME)` with no `(*MARK)` of its name, beside recursion, in native code (JIT1-bt-skipname-ign-rec): VS4r3's `spec::lemma_run_cm_sk` family and `spec_csn::lemma_inert_back` drop `no_recurse` (inert-equal stacks have the same innermost recursion frame, `lemma_ie_rec_open`, so returns and recursion conditions read alike, `lemma_ie_rec_reads`), and so do the NotFound arms of `spec_csm::vm_back_csm` and `spec_csm_rv`; `btskipn::ign_ok` drops `no_recurse`, and `skipn_res_insns` gains `skipir_insns`, 22 words: the charge, then a scan from the top frame down with a cursor in x16 (the stack kept), bailing at a frame whose site is a call's or a return's (where `spec::skip_search` is `Call`), one charge per round (JS2's paid backward edge), the call link's checks per frame, and at the base a branch to the backtrack routine; JS3' (`lemma_skipir_resume`, `lemma_skipir_round`, `lemma_skipir_back`, `lemma_skip_none_r`), the certificate (`lemma_skipir_cert`), the flags (`lemma_skipir_flags`) and JS7 (`lemma_skipir_lowered`). `bt_census` moves no program: testinput2:4801 (`0(?0)\|(1)(*THEN)(*SKIP:0)(*FAIL)`) also needs BT-recurse-then to take a named verb (`btrecurse::rt_ok_x`); golden.txt does not change |
| BT-skipname-hid | a `(*SKIP:NAME)` whose marks an atomic group drops, in native code (JIT1-bt-skipname-hid): where one `(*SKIP:NAME)` sits outside every atomic group, every `(*MARK)` inside one, and no `(*SKIP)` is unnamed (`btskipn::hid_of`, of the instructions alone; no recursion, no bail class, `hid_route`), `skipn_res_insns` gains `skips_insns`, 18 + 2m words: BT-skipname-ign-rec's scan with the sites' compares (each to the bail exit) in place of the recursion's, so a frame whose site is in the set bails and with none left the verb is ignored, as `vm_back_csm`'s NotFound arm; JS3' (`lemma_skips_resume`, `lemma_skips_round`, `lemma_skips_back`, `lemma_skip_none_s`), the certificate (`lemma_skips_cert`), the flags (`lemma_skips_flags`) and JS7 (`lemma_skips_lowered`). `skips_named_marks` and `ign_x` count it as an ignore template where its code has one (`btskipn::hid_on`: outside UTF mode, with no recursion), so an attempt upstream never re-runs stays on the VM; a UTF one has the bail class, keeps the scan and runs such attempts natively. testinput1:6318 `a(?>(*:X))(*SKIP:X)(*F)\|(.)` had code that bailed on every backtrack into the verb; it now answers. `bt_census` moves no program |

### 3.11 The named rows

These are the benchmark rows whose patterns run on the VM, from the census that chose the design
(2026-10-30). Each has a lookbehind or a backreference, so layer 1 alone encodes none of them:

| row | pattern | VM program |
|---|---|---|
| grep P3 | `(?<=#include <)linux/[a-z_]+\.h>` | a fixed lookbehind, literals, a possessive class repeat |
| git grep | `(?<=#include <)linux/\w+\.h>` | the same form |
| grep log | `(?<=status=)5\d\d\b` | a fixed lookbehind, a char, two classes, `\b` |
| grep log | `\b(\w+) \1\b` | `\b`, a capture, a possessive class repeat, a `Backref` |

The PHP validate and markdown rows run on the linear engine (one-pass tables, the dense DFA or
its bounded backtracker), not the VM.

### 3.12 The census

`linear::native::bttests::bt_census` counts what keeps VM programs off native code. For
each program the linear engine does not take, it names the families `bt_covered` refuses: each
lookaround (the one-step form `vm::assert::simple_step` decides apart), verbs, atomic groups,
recursion, `Cond`, `Repeat`, `NullCheck`, caseless and duplicate-name backreferences, the Unicode
items, script runs, callouts, memo points (until BT-memo, below) and the encoder's limits. It reads upstream's
testinput 1, 2, 4 and 5, and the `OPTIONS<TAB>PATTERN` lines of the file `CENSUS_PATTERNS`
names (OPTIONS of `imsxuU`, `U` for UCP, or `-`):

```sh
CENSUS_PATTERNS=<file> cargo test --release -p cg-pcre2 --lib bt_census -- --ignored --nocapture
```

A layer's PR states the programs it moves from "VM, refused" to "VM, native". BT-verbs
moved 106: testinput1 from 146 native and 347 refused to 231 and 262 (85), testinput2 from 29 and
230 to 50 and 209 (21); testinput4 and 5 (UTF, where verbs stay refused) and the encoder's rows
did not change. BT-ref-i moved 8: testinput1 from 231 native and 262 refused to 238 and
255 (7), testinput2 from 50 and 209 to 51 and 208 (1); testinput4 and 5 (UTF, where caseless
references stay refused) did not change, and testinput1's encoder row went from 7 to 8 (a
caseless program with more groups than the layout takes). BT-cond moved 28: testinput1
from 238 native and 255 refused to 259 and 234 (21), testinput2 from 51 and 208 to 58 and 201
(7); testinput4 and 5 (UTF, where conditions stayed refused until BT-u-cv) did not change, and testinput1's
encoder row went from 8 to 9 (a conditional program with more groups than the layout takes).
BT-count moved 58: testinput1 from 259 native and 234 refused to 303 and 190 (44),
testinput2 from 58 and 201 to 72 and 187 (14); testinput4 and 5 (UTF, where counted groups
stayed refused until BT-u-cv) did not change, and the encoder rows went from 9 to 10 in testinput1 and from 2 to 3 in
testinput2 (a counted program with more groups than the layout takes, and one with a recursion
condition). Memo-planned programs with a counted group stay on the VM: testinput1's 15
`NullCheck+memo` programs are now in its `memo` row (31 to 46). BT-recurse's first slice
moves 80 recursion programs to native code: testinput1 from 303 and 190 to 341 and 152 (38),
testinput2 from 72 and 187 to 113 and 146 (41), testinput4 from 5 and 68 to 6 and 67 (1); the
ones outside UTF mode with no verb, atomic group or lookaround, where no group can call itself
back at the position it was entered at and no called group's end is reached again in its own
call level, whose other items fit the layout. The census's new `Recurse+cut` row counts the
recursion programs `bt_covered` still refuses (testinput1 26, testinput2 14). Cost rows
(`recurse-*` in bench/cg-pcre2-bench.c): the flat and nested rows run faster
native than on the VM; a return at 32K depth (`recurse-deep-parens`) costs up to about 8%;
the rows with a called group run inline inside a repeat stay on the VM. BT-look-cond
moves 34 assertion condition programs to native code: testinput1 from 341
native and 152 refused to 366 and 127 (25), testinput2 from 113 and 146 to 122 and 137 (9); the
`Look` row goes from 34 to 9 programs alone in testinput1 and from 60 to 50 in testinput2. The
conditions left there have a verb beside them (`(*THEN)`, `(*SKIP)` in or after the condition),
or are not `look_c_at`'s; testinput4 and 5 (UTF) did not change. BT-accept
moves 21 `(*ACCEPT)` programs to native code: testinput1 from 366 native and 127 refused
to 377 and 116 (11), testinput2 from 122 and 137 to 132 and 127 (10); the `Verb` row goes from 26
to 14 programs alone in testinput1 and from 21 to 11 in testinput2. The `(*ACCEPT)` programs left
there have a recursion or a verb beside it, or are named; testinput2's `Look` row grows from 50
to 55 alone (`(*ACCEPT)` was the other blocker beside a `(*scan_substring:)` or non-atomic
lookaround); testinput4 and 5 (UTF) did not change. BT-accept-b leaves the census's
testinput figures as they were: the `(*ACCEPT)` programs beside a verb there carry modifiers
the census skips (`I`, `aftertext`, `B`). Given through `CENSUS_PATTERNS`, all three
(`a(*SKIP)c|b(*ACCEPT)|`, `a(*SKIP)c|b(*ACCEPT)cd(*ACCEPT)|x` and
`A(*PRUNE)B(*SKIP)C(*THEN)D(*COMMIT)E(*F)F(*FAIL)G(?!)H(*ACCEPT)I`) go from "VM, refused" to
"VM, native". BT-look-cond-v moves
6 assertion condition programs with verbs beside them to native code: testinput1 from 377 native
and 116 refused to 380 and 113 (3), testinput2 from 132 and 127 to 135 and 124 (3). The 7 such
programs left have a verb inside the condition's assertion (`(?(?!b(*SKIP)a)bn|bnn)`); testinput4
and 5 (UTF) and the encoder rows did not change. Its second slice moves those 7 to native code:
testinput1 from 380 native and 113 refused to 386 and 107 (6), testinput2 from 135 and 124 to 136
and 123 (1), and the `Look:cond(verb)` row is gone; nothing else moved. BT-recurse-cut's first
slice moves 8 recursion programs beside an atomic group or a group lookaround to native
code: testinput1 from 386 native and 107 refused to 392 and 101 (6), testinput2 from 136 and 123
to 138 and 121 (2); `Recurse+cut` goes from 26 to 19
in testinput1 and from 14 to 11 in testinput2, and two more programs it took leave it for the
`encoder` row (testinput1's `(?1)()((((((\1++))\x85)+)|))` and testinput2's
PHP-variable pattern, which the layout refuses). The rest of `Recurse+cut`: verbs beside
recursion (the second slice), calls inside a lookbehind and `\K` reached through a call in a
lookahead (the third), and the recursion loop and `rec_end_once` refusals.

BT-ref-iU moves 6 of VS-ref-iU's 21 UTF or UCP programs to native code: testinput4
from 6 native and 67 refused to 8 and 65, testinput5 from 2 and 62 to 6 and 57 (one more there is now "VM, stateless": its other refusal
is a `BackrefList`, not a census family). Of the 21, 13 stay out for their caseless characters
at or above U+0080 (the encoder's row: the emitter refuses those items with or without the
reference) and 2 for their mode (UCP outside UTF mode, Turkish casing).

BT-recurse-v's first slice (which takes over BT-recurse-cut's second) moves 7 programs
with `(*COMMIT)`, `(*PRUNE)` or `(*SKIP)` beside recursion to native code: testinput1 from 392
native and 101 refused to 398 and 95 (6), testinput2 from 138 and 121 to 139 and 120 (1);
`Recurse+cut` goes from 19 to 13 in testinput1 and from 11 to 10 in testinput2, and nothing else
moved (the `encoder` rows stay 15 and 7; testinput4 and 5, UTF, did not change). The two verb
programs left there have `(*THEN)` beside recursion (testinput2's `^.*? (?1) c
(?(DEFINE)(a(*THEN)b))` and `^(X(*THEN)Y|AB){0}(?1)`, the second slice); the rest of
`Recurse+cut` is the recursion loop (12), `rec_end_once` (7) and `\K` through a call (2).

Its second slice moves the first of those two, `^.*? (?1) c (?(DEFINE)(a(*THEN)b))` (no
`ThenBranch` marker: its `(*THEN)` belongs to no alternation), to native code: testinput2 from
139 native and 120 refused to 140 and 119; `Recurse+cut` goes from 10 to 9 there, and nothing
else moved. `^(X(*THEN)Y|AB){0}(?1)` stays: its `(*THEN)` is scoped by a `ThenBranch` marker,
whose choice points the boundary pairs across the calls' levels.

BT-recurse-then moves that one, `^(X(*THEN)Y|AB){0}(?1)`, to native code: testinput2
from 249 native and 21 refused to 250 and 20 (a program of `spec_rt::rt_ok`); nothing else
moved, and testinput1, 4 and 5 did not change.

BT-nounit (its first slice) lets the emitter take 15 UTF programs with an item no unit
passes: testinput4's 3 (`(\x{10a})\1`, `(?=Я)` under `/i`, and `(?<=[\x{100}\x{200}])X`) and
testinput5's 12 (the `(ȺȺȺ)\1` and `(ⱥⱥ)\1` family); both `encoder` rows there go to 0. Each
is a UTF program with a no-unit item, so `vm::bt::any_no_unit_x` routes all 15 to
the VM (the census's `nounit-utf` row): testinput4 stays at 8 native and 65 refused,
testinput5 at 6 and 57, and testinput1 and 2 did not change.
13 of the 15 are the caseless references BT-ref-iU's paragraph above left out for their
caseless characters (testinput4's `(\x{10a})\1` and testinput5's 12); the other 2, `(?=Я)` and
`(?<=[\x{100}\x{200}])X`, have no reference. So of VS-ref-iU's 21, the 6 stay native, the 13
are emitted but routed to the VM, and 2 stay out for their mode (`(\xc1)\1` in UCP mode outside
UTF, and `(*TURKISH_CASING)(.) \1`), which BT-nounit's later slices and BT-ref-iU's follow-up are to
take. The 2 caseless
sets (`(ΣΆΜΟΣ) \1`, `(σάμος) \1`) are not among the 21: the census counts them in its
`CaselessSet` row, and they stay out too (BT-nounit's second slice). Given code, the 15 would pay a
native attempt where the VM ran alone: on a subject of wide characters each start bails at its
first unit at or above 0x80 and the VM then takes it (+10% to +69% per call). The route
keeps them on the VM until a wide-item template lets them answer natively. It covers a UTF
program whose no-unit item comes after a unit test too (`(a\x{10a}b|ab)\1`,
`x([\x{100}-\x{200}]?)y\1`): an attempt that reaches the item at a wide unit bails there, which
cost +23% to +81% over the VM alone on subjects holding the item's character.

BT-u-cv (its first slice) lets the emitter take 12 UTF programs with a condition on the
capture state, a counted group's test or an empty-iteration check, and moves 8 of them to
native code: testinput5 from 6 native and 57 refused to 14 and 49 (the `(Y)X\1{2,4}b` and
`(\x{123})X\1{2,4}b` families' greedy and lazy forms, 4; `(a)bc\1*`; the `(..)\1{2,}` family,
3). testinput4's 4 (the `^(\x{23a})\1*(.)` family under `/i`) lead with a caseless `Ⱥ` no unit
passes, so `vm::bt::any_no_unit_x` routes them to the VM (the census's `nounit-utf` row goes
from 3 to 7): testinput4 stays at 8 and 65, and testinput1 and 2 did not change. Their `Cond`,
`Repeat` and `NullCheck` rows go to 0 in both; the programs those rows held beside another
family stay out for it (script runs, lookarounds, caseless sets, `(*TURKISH_CASING)(.) \1`),
and so do the possessive `{2,4}+` forms (an atomic group), the two `(?&אABC)` recursions and the
40-group recursion. golden.txt gains 13 `bt` lines (the 12 and testinput4's
`(?:\x{100}){3}b`, which the linear engine takes), no line moves. An attempt of such a program
at a start whose unit is at or above 0x80 would bail at its first unit and run again on the VM,
and a call that takes native attempts then left the driver's plain route for the full one, which
cost +18% to +68% on wide subjects. So `vm::bt::native_attempt` leaves such an attempt to the
VM, and a profile of the program's attempts (`vm::bt::note_wide`) turns its code off, as if
none was made (`bt_ask`), when more than one in eight of a window of 64 start at such a unit or
bail (status 3); a window that keeps the code starts the next, so subjects that turn wide later
still turn it off. The call in which the profile decides takes no native attempt after that
(`state.bt.on`), so it pays the native runs of at most one window, not one per attempt;
the deep-frame profile (`note_deep`) and the `(*SKIP:NAME)` bail profile (`note_skip`:
more than one in two of a window of 64 runs bailing with status 2) do the same. Neither
changes an answer: each only picks a path.

BT-u-rec (BT-u-cv's second slice) moves testinput4's two named recursions,
`^(?'אABC'...)(?&אABC)(?P=אABC)` and `^(?'אABC'...)(?&אABC)`, to native code: testinput4 from
14 native and 57 refused to 16 and 55, its `Recurse` row going to 0. testinput5 stays at its
figures: the 41-group recursion gets the emitter's code but `vm::bt::many_pushed_vars_x` keeps
it on the VM (the census's `pushvars` row), and `\x{100}*(\d+|"(?1)")` stays out for its
repeated wide literal (`RepeatOne<Literal>`). testinput1 and 2 did not change. golden.txt gains
3 `bt` lines (the two and the 41-group recursion's words), no line moves.

BT-recurse-lb (BT-recurse-cut's third slice, its first part) moves the 4 programs with a call inside
a
lookbehind into a group that makes no further call to native code: testinput1 from 398 native
and 95 refused to 401 and 92 (`(a)(?<=b(?1))`, `(?<=b(?1))(a)`, `(?<X>a)(?<=b(?&X))`),
testinput2 from 140 and 119 to 141 and 118 (`(?<=b(?1)|zzz)(a)`); `Recurse+cut` goes from 13 to
10 and from 9 to 8, and nothing else moved (testinput4 and 5 did not change). golden.txt does
not change: it already held the 4 programs' words, past the route. The rest of `Recurse+cut` is
the recursion loop, `rec_end_once`, `\K` through a call and `(*THEN)` beside a `ThenBranch`
marker.

BT-vars raises layer 1's variable limit from 16 to 495 (section 3.3), which lets the
emitter take the 22 programs of the `encoder` rows (15 to 0 and 7 to 0), among them
`^(A)(B)(C)(D)(E)(F)(G)(H)(I)\8\9$`, `(a)(b)(c)(d)(e)(f)(g)(h)(i)(j)(k)(l)\12\123`,
`^X(?7)(a)(?|(b)|(q)(r)(s))(c)(d)(Y)` (recursion) and `(?(?=)==)(((((((((?=)))))))))` (an
assertion condition). A frame push copies every variable and a pop copies them back, which past
about 60 variables costs more than the VM's frame (+2.6% at 63 variables, +390% at 243, over
1000 pushes a call), so `vm::bt::many_pushed_vars_x` sends a program with more than
`vm::bt::PUSH_VARS` (48) variables and an instruction that may push a frame to the VM (the
census's `pushvars` row): of the 22 that is only testinput2's 128-group lookbehind (387
variables). On BT-recurse-lb's counts, testinput1 goes from 401 native and 92 refused to 416 and
77, testinput2 from 141 and 118 to 147 and 112; testinput4 and 5 did not change. A program with 17 to 48 variables keeps
its code; for its frames (more than 20 words) the frame region grows to 3 MiB at most
(`vm::bt::FRAMES_MOST_VARS`), and `vm::bt::note_deep` turns its code off when more than one in
eight of a window of 64 native runs bailed on a region at its largest, which each would pay
with a VM rerun (+90% to +139% over main measured with 15 groups). Such a program's frames live
in a region of their own (`vm::bt::LeanBuf`'s `wide`, swapped in for its runs by `vm::bt::wide_in`),
so a match data block shared with a program of small frames keeps that program's region as on
main.

The VM's call is not flat: `Recurse` copies every capture slot and register into its call record
and the return restores them, as a native push and pop do. So since BT-vars-calls a
program with more than 48 variables and a pusher keeps its code when every push the VM pays a
flat frame (or nothing) for rides on a call, up to `vm::bt::CALL_VARS` (128) variables and
`vm::bt::CALL_SCAN` (0x1000) instructions. Rule 1: no greedy or lazy single-item repeat, whose
run pushes with no call in it. Rule 2 (`vm::bt::top_pushes_x`): no choice, repeat, atomic group,
lookaround, condition or verb is reachable from instruction 0 in the top call level (each call
stepped over), so an attempt that makes no call pushes nothing; nor a called group's end, whose
native code pushes the return's mark and scans the frames where the VM's `group_end` outside a
call into the group does nothing, unless a call follows it through writes alone
(`vm::bt::call_next_x`, testinput5's `(x) (?41)`). Rule 3 (`vm::bt::call_free_loop_x`): no cycle
of the level's moves runs through instructions none of which is a call (Kahn's order over the
whole level graph, not only each back edge's range), so each loop iteration pays a VM call. The
cap: inside one call a chain of `k` choices can still push `2^k` times before the call fails,
each a native copy of every variable against the VM's flat frame; over a called chain of 12
`(?:a|a)` the native code is -22% at 93 variables, +2% to +4% at 126, +7% to +9% at 132 and
+26% at 156 (+138% at 306) against main. The rules only pick a path (JS8); no theorem,
template, layout, checker or rlimit reads them.

BT-reflist moves the 3 programs of testinput2's `BackrefList` row to native code
(`(?<N>(?J)(?<N>))(?-J)\k<N>`, `(?J)(?'d'(?'d'\g{d}))`, `(?J:(?|(?'R')(\k'R')|((?'R'))))`):
on BT-vars' counts, testinput2 from 147 native and 112 refused to 150 and 109, and the row is
gone; testinput1, 4 and 5 did not change. golden.txt gains their 3 `bt` lines and no line
moves.

BT-accept-rec moves the 7 programs with an `(*ACCEPT)` beside recursion that
VS-accept-c admitted to native code: testinput1's `(?:(?1)|B)(A(*ACCEPT)XX|C)D` (416 native and
77 refused to 417 and 76) and testinput2's six, `(?1)(?:(b(*ACCEPT))){0}`,
`(?1)(?:(b(*ACCEPT))){0}c`, `(?1)(?:((*ACCEPT))){0}c`, `(?1)c(?(DEFINE)((*ACCEPT)b))`,
`^ (?(DEFINE) (..(*ACCEPT)|...) ) (?1)$` (extended) and `(?1)#(?(DEFINE)(a(.(*ACCEPT).)b))`
(150 and 109 to 156 and 103); the `Verb` row loses them. testinput4 and 5 did not change.
golden.txt gains their 7 `bt` lines and no line moves.

BT-look1-un moves testinput4's 2 one-step UTF lookbehinds over a wide body,
`(?<=a\x{100}b)cd` and `(?<=a\x{100000}b)cd`, to native code (8 native and 65 refused to 10
and 63); the `Look1` row goes from 2 to 0, and testinput1, 2 and 5 did not change. golden.txt
gains their 2 `bt` lines and no line moves.

BT-recurse-bsk (BT-recurse-cut's third slice, its second part) moves testinput2's 2 programs with a
`\K`
a call inside a lookahead reaches to native code (`(?=.{10}(?1))x(\K){0}`,
`(?=.{5}(?1))\d*(\K){0}`): 156 native to 158, `Recurse+cut` from 8 to 6; testinput1, 4 and 5
did not change. golden.txt does not change. Their subjects whose match the VM answers
`PCRE2_ERROR_BAD_BACKSLASH_K` for bail to the VM (`vm::bt::copy_match_cold`). The rest of
`Recurse+cut` is the recursion loop, `rec_end_once` and `(*THEN)` beside a `ThenBranch` marker.

BT-R (part 1) moves testinput2's `^\R` to native code (on BT-recurse-bsk's counts,
158 native and 101 refused to 159 and 100); testinput1, 4 and 5 did not change. A lone `\R` outside UTF mode takes the
`btnl` template, and its program is laid out as a verb program (`vm::spec_nl::plain_nl`), so its
answer goes through `vm_run_cs`, which runs `\R` since VS-R-c. `(\R)*(.)` stays on
the VM for its memo plan (and testinput5's for UTF mode), and the 6 programs with a
`RepeatOne<AnyNewline>` wait for VS-R's second part. golden.txt gains 1 `bt` line and no
line moves.

BT-prop, on VS-prop, moves 7 programs with a lone `\p{..}` or its repeat to
native code, all outside UTF mode: testinput4 from 10 native and 63 refused to 14 and 57
(`(?=.*b)\pL`, `(?(?=.*b)(?=.*b)\pL|.*c)`, `\p{Zs}*?\R` and `\p{Zs}*\R`, the last two with
BT-R's `\R`), testinput5 from 14 and 49 to 17 and 45 (`(?<=\P{Yi}{3}A)X`,
`\p{Yi}+(\P{Yi}+)(?1)`, `^(?1)\p{Nd}{3}(a)`). In UTF mode layer 1 encodes a property too, but
`vm::bt::any_no_unit_x` leaves every UTF program with one to the VM (the `nounit-utf` row,
which gains `\p{Nd}*+(..)`, `(...)`, `(....)` and `^\pN{3,}+(.)`): an attempt that reaches
it at a wide character would bail and rerun, BT-nounit's cost, until a template decodes
it. Three, `\p{bidi_control}++`, `\p{Bidi_Class : AL}++` and `^\p{Xuc}++`, have no state
item and go to `vm, stateless`; the rest stay out for a lookbehind or a memo plan. The `Prop`
and `RepeatOne<Prop>` rows are gone; testinput1 and 2 did not change. golden.txt gains 166
`bt` lines and no line moves.

BT-cond-R moves 6 programs with a recursion condition to native code: testinput1's
`(?(R)a+|(?R)b)`, `(?(R)a+|((?R))b)`, `((?(R)a+|(?1)b))` and `((?(R1)a+|(?1)b))`, 417
native and 76 refused to 421 and 72, and testinput2's `(?(R)a+|(?R)b)` and
`(?(R)(Sat)urday|(?R(1)),\1)`, on BT-R's counts 159 and 100 to 161 and 98; testinput4 and 5
did not change. The `Cond` rows are gone: the census now counts the other 6 programs with a
recursion condition under `Recurse+cut` (testinput1 10 to 13, testinput2 6 to 9), as
`bt_scan` takes the condition and the recursion checks refuse them:
`((< (?: (?(R) \d++ | [^<>]*+) | (?2)) * >))` (extended; its condition is reached again
inside the repeat, `rec_end_once`), `((?(R)a|(?1)))*` and `((?(R)a|(?1)))+`
(`rec_end_once`), `(?:|(?0).)(?(R)|\z)`
(`rec_loop_free`, a real call at the entry position) and testinput2's two `((abc (?(R)
(?(R1)1) (?(R2)2) X | (?1) (?2) (?R) )))` forms (no chain map). golden.txt gains 12 `bt`
lines (programs that recur in the files) and no line moves. (Superseded in part: BT-link S3
and S4 delete `rec_end_once`, and the three programs it refused here take
native code.)

The called groups' ends route (`btchain::end_reentry_free`) moves testinput2's
PHP-variable lookahead (`(?=(?<regex>...))\{`) back to the VM: 161 native and 98 refused to
160 and 99, `Recurse+cut` 9 to 10; testinput1, 4 and 5 did not change. golden.txt does not
change (it pins the emitter's words, taken or not). (Superseded by BT-link S3, below:
`end_reentry_free` is gone and the lookahead takes native code again.)

BT-rec-shared (a call target `(?R)` and a group share) moves testinput2's two
`((abc (?(R) (?(R1)1) (?(R2)2) X | (?1) (?2) (?R) )))` forms to native code: 160 native and 99
refused to 162 and 97, `Recurse+cut` 10 to 8; testinput1, 4 and 5 did not change. golden.txt
does not change.

BT-recurse-loop (the recursion loop search's false alarms) moves testinput1's
`(?P<L1>(?P<L2>0)|(?P>L2)(?P>L1))` to native code: 421 native and 72 refused to 422 and 71,
`Recurse+cut` 13 to 11, and its RFC 2822 mailbox pattern from `Recurse+cut` to `pushvars` (it
passes the route, and `vm::bt::many_pushed_vars_x` keeps it on the VM). testinput2, 4 and 5 did
not change: testinput2's `((?2){0,1999}())?` passes the loop search and `end_reentry_free`
refuses it. golden.txt does not change. (Superseded by BT-link S3, below: it and
`(a|)*(?1)b` take native code.)

BT-vars-calls (pushes that ride on calls) moves the two `pushvars` programs whose every
push the VM pays for with a call to native code, on BT-memo's counts (below): testinput1's RFC
2822 mailbox pattern (89 variables; 466 native and 26 refused to 467 and 25) and testinput5's
41-group recursion `... A (x) (?41) B` (126 variables, UTF; 21 and 41 to 22 and 40). Over the
mailbox's 11 testinput1 subjects a match call goes from about 730 us to 176 to 183 us (-75%;
upstream's interpreter 158 to 163 us, its JIT 23 to 28 us), and the 41-group's
`(zAx)*600 AxxB` from 482 to 100 us (-79%). testinput2's 128-group lookbehind
stays (387 variables, past `vm::bt::CALL_VARS`, and its lookbehind is reached with no call
made), so `pushvars` goes from 1 to 0 in testinput1 and 5 and stays at 1 in testinput2;
testinput4 did not change. golden.txt does not change (`golden::emit_all` emits past the route).

BT-sr moved none: the census's script runs are testinput4's and 5's, nearly all in UTF
mode, where they stay on the VM (the `ScriptRun` rows stay at 12 and 2; testinput1 and 2 have
none). testinput4's four outside UTF mode (2496 to 2503, each beside a lookbehind) keep their
census rows; golden.txt's 4 new `bt` lines are theirs, which `golden::emit_all` emits past the
route.

BT-R-rep (part 2) moves testinput2's 5 programs with a greedy or possessive repeated
`\R` to native code (`(\R*)(.)`, `^\R{2,3}x`, `^\R{2,3}?x` and `^\R?x`, which upstream's
auto-possessification makes possessive, and `^\R+x`): 162 native and 97 refused to 167 and
92, and the `RepeatOne<AnyNewline>` row is gone; testinput1, 4 and 5 did not change
(testinput5's is in UTF mode). golden.txt gains 5 `bt` lines and no line moves.

BT-rep-lit moves testinput5's `\x{100}*(\d+|"(?1)")` to native code (36 to 37) and
takes the `RepeatOne<Literal>` row away (refused 26 to 23). The two `X\x{123}{2,4}+b` programs go
to "vm, stateless" (10 to 12): they are `spec::specified`, which `bt_scan` never takes, and the
repeated literal was their only family. testinput4's three programs with a repeated literal keep
their other families; testinput1 and 2 have none. golden.txt gains 15 `bt` lines and no line moves.

BT-memo (its first slice) moves the 53 programs memo points alone kept off native code:
testinput1 from 422 native and 71 refused to 466 and 26 (44), testinput2 from 167 and 92 to
173 and 86 (6), testinput5 from 18 and 44 to 21 and 41 (3, in UTF mode: `(\p{Yi}*+\277)*` and
its `?+` and `{0,3}+` forms); one more testinput1 program, refused for memo points and
stateless otherwise, goes to "VM, stateless" (13 to 14). The census no longer counts memo points
as a refusal: its new "VM, native, memo points" row counts the native programs that have them
(44, 6 and 3), and a refused or stateless program that has them carries a `memo` tag in its
combination. They are the atomic and possessive loops real workloads use (`(?>a+|b+|c+)*c`,
`^(\w++|\s++)*$`, `\A(?:[^\"]++|\"(?:[^\"]*+|\"\")*+\")++`, `((?>[^()]+)|\([^()]*\))+`, the
RFC 822 address pattern, `(?=.*[A-Z])(?=.*[a-z])...`); testinput4 did not change. The C API
checks testinput1's 44 and testinput2's 6 against `PCRE2_NO_JIT` at every start of their
subjects (`jit::tests::memo_programs_answer_as_the_vm_over_testinput`); it finds no UTF memo
program with code there, so testinput5's 3 are not among its 50.

BT-callout-nop (its second slice) moves testinput2's 17 programs whose only refusal was a
callout point to native code (173 native and 86 refused to 190 and 69, on BT-memo's counts):
the `Callout` row goes from 19 to the 2 beside recursion, which `spec::co_inst` keeps on the VM.
testinput5's callout program, beside a `\X`, stays; testinput1 and 4 have none. golden.txt
gains 19 `bt` lines (the 2 with recursion among them, as `golden::emit_all` emits past the
route) and no line moves.

BT-mark part 3's route (PR3) moves 1 program with a mark-setting verb to native code:
testinput2:7765, `(*:pear)apple`, from 210 native and 49 refused on main 3670bf8c to 211 and 48 (its `Verb` row
goes from 5 to 4 alone). testinput1, 4 and 5 do not change: the loader skips every block with
the `mark` modifier, which most mark patterns carry. The mark programs left in the `Verb` row
have a `(*SKIP:NAME)` or recursion beside the mark. golden.txt gains that one `bt` line and no
line moves. Through `CENSUS_PATTERNS`, the 139 one-line testinput1 and testinput2 patterns with a
mark-setting verb (their `i`, `m`, `s` and `x` modifiers kept, the others dropped) go from 131
refused to 81 native and 50 refused (8 do not compile); the 50 are `Verb` (45 alone, mostly
`(*SKIP:NAME)`) and `Look+Verb` (5).

BT-stateless takes the `spec::specified` programs `bt_scan` refused for being specified
alone (the "vm, stateless" row) to the native searches, on main 8949dc28: testinput1 from 467
native (44 with memo points) to 480 (44), 13 of its 14 stateless native and the 14th,
`a+b?c+(*FAIL)`, left on the VM by its memo points (`vm::bt::make`); testinput2 from 229 native
and 30 refused to 239 and 31, its 11 stateless gone (10 native, and `(*CRLF)a.b` to the encoder's
row); testinput4 from 7 stateless to 3, the other 4 to `nounit-utf` (18 to 22 refused, a UTF
property no unit passes); testinput5 from 44 native, 15 refused and 13 stateless to 54, 16 and 2
(`^\p{Xuc}++` to `nounit-utf`). 33 programs move to native code. golden.txt does not change:
`golden::emit_all` emits for every program the emitter takes, past the route, so their `bt` lines
were already there.

BT-link S3 (a called group's end reads the call link) moves 10 programs with recursion
to native code, on main ddcc4969: testinput1 from 480 native and 25 refused to 488
and 17 (`Recurse+cut` 11 to 3: the 8 whose called group's end the run reaches again in its own
call level, `rec_end_once`, such as `^([^()]|\((?1)*\))*$`), testinput2 from 239 and 31 to 241
and 29 (`Recurse+cut` 8 to 6: the PHP-variable lookahead and `((?2){0,1999}())?`, which
`end_reentry_free` refused); testinput4 and 5 did not change. The 3 left in testinput1's row are
recursion conditions `rec_end_once` still refuses (BT-link S4). golden.txt changes 151 `bt`
lines, all programs with recursion (the end's words), and gains none.

BT-link S4 (a recursion condition reads the call link) moves those 3 to native code, on
main c21e446b: testinput1 from 488 native and 17 refused to 491 and 14 (`Recurse+cut` 3 to 0:
the extended `<` program, `((?(R)a|(?1)))*` and `((?(R)a|(?1)))+`); testinput2, 4 and 5 did not
change. golden.txt changes 12 `bt` lines, the programs with a recursion condition (the
condition's words), and gains none.

## 4. Seams

The trusted pieces are JIT1's rows S-jit-1 to S-jit-11:
- **S-jit-2**, the instruction model, is the largest. It is checked against the platform
  assembler and co-simulated on the hardware (`exec::cosim_tests`).
- **S-jit-2-x64**, x86-64's instruction model (`op::x64`), is its counterpart: each form's
  meaning and bytes, and that the processor decodes those bytes as the form, since no decoder is
  proved. It is checked the same two ways. Its encodings are checked against the platform
  assembler (`op::x64::tests::encodings_are_the_assembler_s`): every layout the encoder writes,
  with each register field below 8 and at 8 or above, the SIB and mod 01 base forms, and the 66
  and F3 prefixes before the REX. Every form is co-simulated on x86-64 hardware
  (`exec::xcosim_tests`, on x86-64 Linux, so CI's test/amd64 leg) against the model's meaning
  computed by `op::x64::xexec`, which is proved to compute `xstep`. The test compares the
  registers, CF, ZF, the xmm registers, the memory and where each form goes. x86-64 code runs
  with the C API's `x86-jit` feature, on by default, and in its x86-64 tests.
- **S-jit-3** is the mapping and the calls.
- **S-jit-3-x64** is x86-64's: the mapping (none without BMI1) and the System V call, of
  linear code (`exec::pages_call`) and of backtracking code (`exec::pages_call_bt` with `x64`:
  the call is `xbtm::xentry_b`'s and its return the model's run, `xbtn::xbt_ran`).
- **S-jit-5** is the C caller's memory premise. For backtracking code it includes the frame
  region's base being 8-aligned (`btcheck::premise`'s `frames % 8 == 0`): the C API allocates
  the region as a `Vec<u64>`, and `exec::pages_call_bt` bails without a call otherwise. The
  call link's `and x9, x16, #7` then tests a frame pointer's offset from the base.

S-jit-2 and S-jit-2-x64 grew by one form each for the call link (BT-link S0): aarch64's
`and x9, x16, #7` (`check::Insn::AndX9X16`, no flags) with `cbz`/`cbnz x9`, and x86-64's
`and r64, imm8` (`op::x64::Bits::AndImm8`, REX.W 83 /4 ib; CF cleared, ZF the result's), which
the neutral `Op::FrameAlign` lowers to after `mov rbx, r10`. Its flag writes are dead, as
`add`'s and `sub`'s are.
- **S-jit-9** is the calls through `dyn NativeFind` and `dyn NativeBt`.

A second architecture adds its own S-jit-2 and S-jit-3 rows. S-jit-2 stays one row per machine
instruction of each architecture's subset; nothing in the neutral layer (section 2.5) is
trusted but those instruction models (x86-64's in `op::x64`, S-jit-2-x64), so the theorems
above the model stay the same, reached through that architecture's
proved refinement of the operations.
