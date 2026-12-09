//! The program verifier (design 6 rule 3). The interpreter only accepts a
//! [`VerifiedProgram`], which [`verify`] or `verify_compiled` builds. A
//! hand-built program goes through [`verify`]'s checks in every build; a
//! failure is `PCRE2_ERROR_INTERNAL`, never a panic, so a bad program
//! becomes an error instead of a wrong memory access.
//!
//! Checks: jump targets and fall-through stay inside the program, capture
//! slots are below `2 * (captures + 1)`, groups, registers and side-table
//! indices exist, loop bounds are ordered, a `RepeatOne` is followed by a
//! one-character item ([`Inst::is_repeatable`]), and begin/end pairs (atomic
//! groups, lookarounds) are balanced in instruction order, with each
//! `LookStart` naming its own `LookEnd`.
//!
//! The interpreter still uses checked indexing everywhere; the verifier
//! turns a bad program into one early, precise error.
//!
//! The compiler's programs are well formed by proof (T3), so engine.rs
//! verifies them with `verify_compiled`, which runs the checks only in
//! debug builds and builds the same side tables as `verify`.
//!
//! A program that passes also gets its memoization plan: whether it may
//! memoize and at which instructions (`vm/memo.rs`, design 4.3
//! "Memoization"), and a table for each repeated class and each large
//! sorted one ([`VerifiedProgram::class_low`]). Both count in the compiled size
//! ([`VerifiedProgram::side_size`]).

use std::mem::size_of;
use std::ops::Deref;

use cg_pcre2_syntax::codes;
use vstd::prelude::*;

use super::memo::{self, Plan};
use crate::compile::work::Meter;

#[cfg(verus_keep_ghost)]
use super::prog::spec_slot_count;
use super::prog::{Class, ClassProp, Condition, InPlace, Inst, LookKind, Program, PropKind};
use super::unicode;

verus! {

/// Upstream's maximum number of capture groups.
pub const MAX_CAPTURES: u32 = 65535;

/// Why a program was rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyReason {
    /// The program has no instructions.
    Empty,
    /// More capture groups than upstream allows.
    TooManyCaptures,
    /// A jump target is not an instruction index.
    JumpOutOfRange,
    /// Execution can run past the last instruction.
    FallsOffEnd,
    /// A capture slot is `>= 2 * (captures + 1)`.
    SlotOutOfRange,
    /// A group number is above the capture count.
    GroupOutOfRange,
    /// A register index is `>= regs`.
    RegOutOfRange,
    /// A class, literal, list, set, name or callout index is out of range.
    TableIndexOutOfRange,
    /// A loop's `min > max`, a lookbehind's `min > max`, an empty literal,
    /// a class range with `lo > hi`, or a `RepeatOne` whose next
    /// instruction is not a one-character item.
    BadOperand,
    /// An end without a begin, a begin without an end, mismatched kinds,
    /// or a `LookStart` whose `end` is not its partner.
    Unbalanced,
    /// A register a `Capture` takes its start from is also written by a
    /// `RegSet` or `RegIncr` (OV1's position registers).
    CountedPosition,
    /// A `Capture`'s register is not below the instruction count, so
    /// the position-register table it would size is not bounded by the
    /// program (the compiler names each register it allocates in its own
    /// instruction).
    SparseCaptureReg,
    /// Memory for the class tables ran out.
    NoMemory,
}

/// A rejected program: [`VerifyError::code`] is `PCRE2_ERROR_INTERNAL`, or
/// `PCRE2_ERROR_HEAP_FAILED` for [`VerifyReason::NoMemory`]; `pc` and
/// `reason` say what was wrong.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifyError {
    /// `PCRE2_ERROR_INTERNAL` or `PCRE2_ERROR_HEAP_FAILED`
    pub code: i32,
    /// The offending instruction index (0 for program-wide problems).
    pub pc: usize,
    /// What was wrong.
    pub reason: VerifyReason,
}

// ---- what `verify` checks, as specifications (T3) ----

/// `t` is an instruction index.
pub open spec fn target_ok<U>(p: &Program<U>, t: u32) -> bool {
    t < p.insts@.len()
}

/// `g` is a group number: 0 (the whole match) to `captures`.
pub open spec fn group_ok<U>(p: &Program<U>, g: u32) -> bool {
    g <= p.captures
}

/// `r` is a register index.
pub open spec fn reg_ok<U>(p: &Program<U>, r: u32) -> bool {
    r < p.regs
}

/// `l` is a group list, and every group in it exists.
pub open spec fn list_ok<U>(p: &Program<U>, l: u32) -> bool {
    &&& l < p.lists@.len()
    &&& forall|j: int|
        0 <= j < p.lists@[l as int]@.len() ==> group_ok(p, #[trigger] p.lists@[l as int]@[j])
}

/// Execution can go on to the next instruction after `inst`: everything
/// but a jump, a split, `Match` and `Fail`.
pub open spec fn can_fall_through(inst: Inst) -> bool {
    !(inst is Split || inst is Jump || inst is Match || inst is Fail)
}

/// The operands of the instruction at `pc` are in range: jump targets,
/// capture slots, groups, registers and side-table indices exist, bounds
/// are ordered, a `RepeatOne` is followed by an item it can repeat, and a
/// `LookStart`'s `end` is after it.
pub open spec fn inst_ok<U>(p: &Program<U>, pc: int) -> bool {
    match p.insts@[pc] {
        Inst::Literal(i) => i < p.literals@.len() && p.literals@[i as int]@.len() > 0,
        Inst::Class(i) => i < p.classes@.len(),
        Inst::CaselessSet(i) => i < p.sets@.len(),
        Inst::Split { first, second } => target_ok(p, first) && target_ok(p, second),
        Inst::Jump(t) => target_ok(p, t),
        Inst::RegSet { reg, .. } => reg_ok(p, reg),
        Inst::RegIncr { reg } => reg_ok(p, reg),
        Inst::RegSavePos { reg } => reg_ok(p, reg),
        Inst::ScriptRun { reg } => reg_ok(p, reg),
        Inst::Repeat { reg, min, max, exit, .. } => reg_ok(p, reg) && target_ok(p, exit) && min
            <= max,
        Inst::NullCheck { reg, exit } => reg_ok(p, reg) && target_ok(p, exit),
        Inst::Save(slot) => slot < 2 * (p.captures + 1),
        Inst::Capture { group, reg } => 1 <= group <= p.captures && reg_ok(p, reg),
        Inst::RepeatOne { min, max, .. } => {
            &&& min <= max
            &&& pc + 1 < p.insts@.len()
            &&& (p.insts@[pc + 1].repeatable() || p.insts@[pc + 1] is ExtGrapheme)
        },
        Inst::Backref { group, .. } => group_ok(p, group),
        Inst::BackrefCaseless { group, .. } => group_ok(p, group),
        Inst::BackrefList { list, .. } => list_ok(p, list),
        Inst::BackrefListCaseless { list, .. } => list_ok(p, list),
        Inst::LookStart { look, end, cond_no } => {
            &&& target_ok(p, end)
            &&& pc < end
            &&& (cond_no matches Some(no) ==> target_ok(p, no))
            &&& match look.kind {
                LookKind::Ahead => true,
                LookKind::Behind { min, max } => min <= max,
                LookKind::ScanSubstring { list } => list_ok(p, list),
            }
        },
        Inst::Recurse { group, target, returns } => {
            &&& group_ok(p, group)
            &&& target_ok(p, target)
            &&& (returns matches Some(l) ==> list_ok(p, l))
        },
        Inst::GroupEnd { group } => group_ok(p, group),
        Inst::Cond { cond, no } => target_ok(p, no) && match cond {
            Condition::Group(g) => group_ok(p, g),
            Condition::RecursionGroup(g) => group_ok(p, g),
            Condition::GroupList(l) => list_ok(p, l),
            Condition::RecursionList(l) => list_ok(p, l),
            Condition::Recursion => true,
        },
        Inst::Verb { name, .. } => name matches Some(n) ==> n < p.verb_names@.len(),
        Inst::Callout(i) => i < p.callouts@.len(),
        // #1825: the native view's item; a VM program never holds it.
        Inst::LiteralAlt { .. } | Inst::BackrefWide { .. } | Inst::AnyWide { .. } | Inst::PropWide { .. } => false,
        // VS-nlw: the native view's `\R`; a VM program never holds it.
        Inst::NlWide => false,
        _ => true,
    }
}

/// The side tables are well formed: class ranges are ordered, lists are
/// not empty, and every named group is a capture group.
pub open spec fn tables_ok<U>(p: &Program<U>) -> bool {
    &&& forall|k: int, j: int|
        0 <= k < p.classes@.len() && 0 <= j < p.classes@[k].ranges@.len() ==> {
            let r = #[trigger] p.classes@[k].ranges@[j];
            r.0 <= r.1
        }
    &&& forall|k: int| 0 <= k < p.lists@.len() ==> (#[trigger] p.lists@[k])@.len() > 0
    &&& forall|k: int|
        0 <= k < p.names@.len() ==> 1 <= (#[trigger] p.names@[k]).group <= p.captures
}

/// Everything an interpreter's bounds rely on: a non-empty program (no
/// longer than `usize::MAX`, as every `Vec` is), at most [`MAX_CAPTURES`]
/// groups, well-formed side tables, every instruction's operands in
/// range, and no instruction that falls through past the end.
pub open spec fn wf_ranges<U>(p: &Program<U>) -> bool {
    &&& p.insts@.len() > 0
    &&& p.insts@.len() <= usize::MAX
    &&& p.captures <= MAX_CAPTURES
    &&& tables_ok(p)
    &&& forall|pc: int| 0 <= pc < p.insts@.len() ==> inst_ok(p, pc)
    &&& forall|pc: int|
        0 <= pc < p.insts@.len() && can_fall_through(#[trigger] p.insts@[pc]) ==> pc + 1
            < p.insts@.len()
}

/// A begin instruction not yet ended, scanning in instruction order.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Open {
    Atomic,
    Look { end: usize },
}

/// One instruction's effect on the stack of open begins: `AtomicStart`
/// and `LookStart` push, `AtomicEnd` pops an atomic begin and `LookEnd` at
/// `pc` pops the `LookStart` whose `end` is `pc`; `None` when the end does
/// not match.
pub(crate) open spec fn step_open(st: Seq<Open>, inst: Inst, pc: int) -> Option<Seq<Open>> {
    match inst {
        Inst::AtomicStart => Some(st.push(Open::Atomic)),
        Inst::AtomicEnd => if st.len() > 0 && st.last() == Open::Atomic {
            Some(st.drop_last())
        } else {
            None
        },
        Inst::LookStart { end, .. } => Some(st.push(Open::Look { end: end as usize })),
        Inst::LookEnd => if st.len() > 0 && st.last() == (Open::Look { end: pc as usize }) {
            Some(st.drop_last())
        } else {
            None
        },
        _ => Some(st),
    }
}

/// The begins open after the first `n` instructions.
pub(crate) open spec fn open_after(insts: Seq<Inst>, n: nat) -> Option<Seq<Open>>
    decreases n,
{
    if n == 0 {
        Some(Seq::empty())
    } else {
        match open_after(insts, (n - 1) as nat) {
            Some(st) => step_open(st, insts[n - 1], n - 1),
            None => None,
        }
    }
}

/// In a balanced program every prefix's scan has a stack: a `None`
/// stays `None` to the end.
proof fn lemma_open_some(insts: Seq<Inst>, n: nat)
    requires
        balanced(insts),
        n <= insts.len(),
    ensures
        open_after(insts, n) is Some,
    decreases insts.len() - n,
{
    if n < insts.len() {
        lemma_open_some(insts, n + 1);
    }
}

/// Begin/end pairs (atomic groups, lookarounds) are balanced in
/// instruction order, and each `LookEnd` closes the `LookStart` that names
/// it.
pub closed spec fn balanced(insts: Seq<Inst>) -> bool {
    open_after(insts, insts.len()) == Some(Seq::<Open>::empty())
}

/// A scan that ends with nothing open is [`balanced`] (for the compiler,
/// which builds the scan without seeing `balanced`'s definition).
pub(crate) proof fn lemma_balanced_intro(insts: Seq<Inst>)
    requires
        open_after(insts, insts.len()) == Some(Seq::<Open>::empty()),
    ensures
        balanced(insts),
{
}

/// What [`verify`] checks (module documentation): the ranges
/// ([`wf_ranges`]) and the balance of begin/end pairs.
pub open spec fn wf<U>(p: &Program<U>) -> bool {
    wf_ranges(p) && balanced(p.insts@)
}

/// A prefix of a scan that ends without a mismatch has none either.
proof fn lemma_open_prefix(insts: Seq<Inst>, n: nat, m: nat)
    requires
        n <= m,
        open_after(insts, m) is Some,
    ensures
        open_after(insts, n) is Some,
    decreases m - n,
{
    if n < m {
        assert(open_after(insts, (m - 1) as nat) is Some);
        lemma_open_prefix(insts, n, (m - 1) as nat);
    }
}

/// The `Look` a `LookStart` at `i` pushes (at stack index `depth`) stays
/// on the stack until the instruction at its `end` pops it, and only a
/// `LookEnd` there can.
proof fn lemma_look_kept(insts: Seq<Inst>, i: int, end: u32, depth: int, n: nat)
    requires
        0 <= i < end,
        i + 1 <= n <= insts.len(),
        insts.len() <= usize::MAX,
        open_after(insts, insts.len()) is Some,
        insts[i] matches Inst::LookStart { end: e, .. } && e == end,
        depth == open_after(insts, (i + 1) as nat)->Some_0.len(),
    ensures
        (n > end && insts[end as int] is LookEnd) || {
            let st = open_after(insts, n)->Some_0;
            st.len() >= depth && st[depth - 1] == (Open::Look { end: end as usize })
        },
    decreases n - (i + 1),
{
    lemma_open_prefix(insts, n, insts.len());
    lemma_open_prefix(insts, i as nat, insts.len());
    if n > i + 1 {
        let m = (n - 1) as nat;
        lemma_look_kept(insts, i, end, depth, m);
        if !(m > end && insts[end as int] is LookEnd) {
            let st = open_after(insts, m)->Some_0;
            let pc = m as int;
            assert(open_after(insts, n) == step_open(st, insts[pc], pc));
            match insts[pc] {
                Inst::AtomicStart => {
                    assert(st.push(Open::Atomic)[depth - 1] == st[depth - 1]);
                },
                Inst::LookStart { end: e2, .. } => {
                    assert(st.push(Open::Look { end: e2 as usize })[depth - 1] == st[depth - 1]);
                },
                Inst::AtomicEnd => {
                    if st.len() == depth {
                        assert(st.last() != Open::Atomic);
                    } else {
                        assert(st.drop_last()[depth - 1] == st[depth - 1]);
                    }
                },
                Inst::LookEnd => {
                    if st.len() == depth {
                        assert(pc == end);
                    } else {
                        assert(st.drop_last()[depth - 1] == st[depth - 1]);
                    }
                },
                _ => {},
            }
        }
    }
}

/// In a well-formed program every `LookStart`'s `end` is a `LookEnd`.
pub proof fn lemma_look_end<U>(p: &Program<U>, i: int)
    requires
        wf(p),
        0 <= i < p.insts@.len(),
    ensures
        p.insts@[i] matches Inst::LookStart { end, .. } ==> p.insts@[end as int] is LookEnd,
{
    if let Inst::LookStart { end, .. } = p.insts@[i] {
        let insts = p.insts@;
        assert(inst_ok(p, i));
        lemma_open_prefix(insts, i as nat, insts.len());
        let depth = open_after(insts, (i + 1) as nat)->Some_0.len() as int;
        lemma_look_kept(insts, i, end, depth, insts.len());
    }
}

/// A well-formed program, from [`verify`] or `verify_compiled`. Read-only:
/// it derefs to the [`Program`] and cannot be changed without verifying
/// again. It also
/// carries what memoization knows about the program ([`memo::Plan`],
/// design 4.3 "Memoization") and the class tables, computed once here.
#[derive(PartialEq, Eq)]
#[verifier::reject_recursive_types(U)]
pub struct VerifiedProgram<U> {
    prog: Program<U>,
    plan: Plan,
    /// See [`VerifiedProgram::class_low`].
    class_low: Vec<ClassTable>,
    /// See [`VerifiedProgram::class_runs`].
    class_runs: Vec<u32>,
    /// See [`VerifiedProgram::pos_regs`].
    pos_regs: Vec<bool>,
    /// See [`VerifiedProgram::rep_info`].
    rep_info: Vec<RepInfo>,
    /// Whether the compile's optimization flags left auto-possessification
    /// on and it kept within upstream's call budget, for
    /// [`RepInfo::declined`] ([`verify_compiled`], #2240).
    possess: bool,
    /// The backtracking JIT's native code, made on demand (`bt.rs`).
    bt: super::bt::BtCell<U>,
}

impl<U> VerifiedProgram<U> {
    /// The program is well formed and the tables are its own. Every
    /// `VerifiedProgram` is built by `side_tables`, which [`verify`] and
    /// `verify_compiled` end in and which requires `wf`, and its fields
    /// are private, so verified code anywhere gets this from the value
    /// ([`VerifiedProgram::verified`], DR1).
    #[verifier::type_invariant]
    closed spec fn inv(&self) -> bool {
        wf(&self.prog) && self.tables_ok()
    }

    /// A `VerifiedProgram` holds [`VerifiedProgram::inv`]: its program is well formed and its tables, the position-register
    /// table among them, are its own (DR1). Ghost only: it compiles to
    /// nothing.
    #[inline(always)]
    pub(crate) fn verified(&self)
        ensures
            wf(&self.program()),
            wf_ranges(&self.program()),
            pos_regs_ok(&self.program(), self.spec_pos_regs()),
            self.tables_ok(),
    {
        proof {
            use_type_invariant(self);
        }
    }

    /// The verified program.
    pub closed spec fn program(&self) -> Program<U> {
        self.prog
    }

    /// The class tables.
    pub(crate) closed spec fn tables(&self) -> Seq<ClassTable> {
        self.class_low@
    }

    /// The class repeats' instruction indexes.
    pub(crate) closed spec fn runs(&self) -> Seq<u32> {
        self.class_runs@
    }

    /// The position-register table.
    pub(crate) closed spec fn spec_pos_regs(&self) -> Seq<bool> {
        self.pos_regs@
    }

    /// Every class table is its class's membership below 256, and the
    /// tables are sorted by class index (`class_low`'s binary search), and
    /// every repeated class with ranges or properties has one unless an
    /// operand does not convert; the one-unit repeats' indexes are strictly increasing and each is a
    /// `RepeatOne` followed by a [`run_item`] (`class_runs`' binary search),
    /// and every such repeat whose index fits a `u32` is listed; the
    /// position-register table flags exactly the registers a `Capture`
    /// reads and is one past the highest of them long.
    pub closed spec fn tables_ok(&self) -> bool {
        &&& tables_ok_for(&self.prog, self.class_low@)
        &&& tables_sorted(self.class_low@)
        &&& tables_cover(&self.prog, self.class_low@, self.prog.insts@.len() as int)
        &&& runs_ok(&self.prog, self.class_runs@)
        &&& runs_cover(&self.prog, self.class_runs@, self.prog.insts@.len() as int)
        &&& pos_regs_ok(&self.prog, self.pos_regs@)
        &&& pos_regs_tight(&self.prog, self.pos_regs@)
        &&& rep_info_ok(&self.prog, self.class_runs@, self.rep_info@)
    }

    /// The verified program, by reference (what `Deref` gives), for
    /// verified code, which cannot use `Deref`.
    #[inline(always)]
    pub(crate) fn as_program(&self) -> (r: &Program<U>)
        ensures
            *r == self.program(),
    {
        &self.prog
    }

    /// Gives the program back (to change it and verify again).
    pub fn into_inner(self) -> (r: Program<U>)
        ensures
            r == self.program(),
    {
        self.prog
    }

    /// The class tables, sorted by class index: one for each class with
    /// ranges or properties that a `RepeatOne` repeats
    /// ([`repeated_class`]), giving its membership of every value below
    /// 256, and one for each class no `RepeatOne` repeats with more than
    /// [`SEARCH_ABOVE`] ranges, sorted ([`lone_class`], #2336), so that
    /// `Machine::class_hit` searches them. A class has none when it is
    /// neither, has only a bitmap, or has a property operand that does
    /// not convert.
    pub(crate) fn class_low(&self) -> (r: &[ClassTable])
        ensures
            r@ == self.tables(),
    {
        self.class_low.as_slice()
    }

    /// The `RepeatOne`s whose item is a one-unit item ([`run_item`]: a
    /// class, a character or `.`, `\C`), by instruction index in
    /// increasing order: an index here numbers the repeat's entry in
    /// `MatchState`'s run table (`exec.rs`, #316, #407), so the table's
    /// size does not depend on where in the program a repeat sits.
    pub(crate) fn class_runs(&self) -> (r: &[u32])
        ensures
            r@ == self.runs(),
    {
        self.class_runs.as_slice()
    }

    /// The decoded `RepeatOne`s, by instruction index ([`RepInfo`],
    /// [`rep_info_ok`], #1879): `repeat_one` and `greedy_back` read a
    /// repeat's item, mode, `class_rep` and run index from here instead
    /// of decoding them at each match step.
    pub(crate) fn rep_info(&self) -> (r: &[RepInfo])
        ensures
            r@ == self.reps(),
            rep_info_ok(&self.program(), self.runs(), r@),
    {
        proof {
            use_type_invariant(self);
        }
        self.rep_info.as_slice()
    }

    /// The decoded `RepeatOne`s.
    pub(crate) closed spec fn reps(&self) -> Seq<RepInfo> {
        self.rep_info@
    }

    /// The position-register table ([`pos_regs_ok`], OV1): which
    /// registers hold a group's start, for a recursion's restore.
    pub(crate) fn pos_regs(&self) -> (r: &[bool])
        ensures
            r@ == self.spec_pos_regs(),
    {
        self.pos_regs.as_slice()
    }

    /// What memoization knows about the program: its memo points (none
    /// when it does not memoize, `vm/memo.rs`).
    pub fn memo_plan(&self) -> (r: &Plan)
        ensures
            *r == self.spec_plan(),
    {
        &self.plan
    }

    /// The memoization plan ([`VerifiedProgram::memo_plan`]).
    pub closed spec fn spec_plan(&self) -> Plan {
        self.plan
    }

    /// The bytes verification added beside the program: the memoization
    /// plan, the class tables, the class repeats' indexes and the decoded
    /// repeats ([`VerifiedProgram::rep_info_size`]). The compiled size
    /// (`Info::size`, and the `max_pattern_compiled_length` check) is
    /// `compile::compiled_size` plus this.
    pub fn side_size(&self) -> usize {
        self.class_low
            .len()
            .saturating_mul(size_of::<ClassTable>())
            .saturating_add(self.class_runs.len().saturating_mul(size_of::<u32>()))
            .saturating_add(plan_size(&self.plan))
            .saturating_add(self.rep_info_size())
    }

    /// The bytes of the decoded repeats (`rep_info`, #1879): one entry
    /// per instruction, decoded or not.
    pub fn rep_info_size(&self) -> usize {
        self.rep_info.len().saturating_mul(size_of::<RepInfo>())
    }
}

impl<U> Deref for VerifiedProgram<U> {
    type Target = Program<U>;
    fn deref(&self) -> &Program<U> {
        &self.prog
    }
}

/// A repeated or large class's membership below 256
/// ([`VerifiedProgram::class_low`]).
#[derive(Clone, Debug, PartialEq, Eq)]
#[verifier::allow(autoderive_clone_without_spec)]
pub(crate) struct ClassTable {
    /// The class index ([`Program::classes`]).
    pub(crate) class: u32,
    /// Every value below 256 in the class, negation included, as a class
    /// with only a bitmap.
    pub(crate) low: Class,
    /// The class's ranges are sorted and disjoint ([`ranges_sorted`]), so
    /// `Machine::class_has` may search them (#2071). `false` says nothing.
    pub(crate) sorted: bool,
}

/// Every table is its class's membership below 256 ([`low_of`]), and a
/// table that says its class's ranges are sorted is right
/// ([`ranges_sorted`]).
spec fn tables_ok_for<U>(p: &Program<U>, tables: Seq<ClassTable>) -> bool {
    forall|k: int|
        0 <= k < tables.len() ==> {
            let t = #[trigger] tables[k];
            &&& t.class < p.classes@.len()
            &&& low_of(p.classes@[t.class as int], t.low)
            &&& (t.sorted ==> ranges_sorted(p.classes@[t.class as int].ranges@))
        }
}

/// Inclusive ranges, each ordered (`lo <= hi`), in increasing order and
/// apart: every range ends below the start of each range after it, so
/// at most one range holds a character, and a binary search on the
/// ranges' ends finds it (`exec::ranges_search`, #2071).
pub(crate) open spec fn ranges_sorted(s: Seq<(u32, u32)>) -> bool {
    &&& forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).0 <= s[i].1
    &&& forall|i: int, j: int| 0 <= i < j < s.len() ==> (#[trigger] s[i]).1 < (#[trigger] s[j]).0
}

/// A normalized list ([`cg_pcre2_syntax::ir::wf`]: sorted, disjoint and
/// not adjacent) is sorted and apart, the weaker [`ranges_sorted`]
/// (#2335).
pub(crate) proof fn lemma_wf_sorted(s: Seq<(u32, u32)>)
    requires
        cg_pcre2_syntax::ir::wf(s),
    ensures
        ranges_sorted(s),
{
}

/// Every class's ranges are sorted and apart ([`ranges_sorted`]): what
/// `compile::compile` proves of the classes it makes (#2335), so that
/// [`verify_compiled`] gives the side tables `sorted` without a check.
/// Closed, so that the compiler's invariant carries it as one term; read
/// it through [`lemma_classes_sorted_at`].
pub closed spec fn classes_sorted(s: Seq<Class>) -> bool {
    forall|k: int| 0 <= k < s.len() ==> ranges_sorted(#[trigger] s[k].ranges@)
}

/// [`classes_sorted`] of no class.
pub(crate) proof fn lemma_classes_sorted_empty(s: Seq<Class>)
    requires
        s.len() == 0,
    ensures
        classes_sorted(s),
{
}

/// [`classes_sorted`] of classes with one more whose ranges are sorted.
pub(crate) proof fn lemma_classes_sorted_push(s: Seq<Class>, c: Class)
    requires
        classes_sorted(s),
        ranges_sorted(c.ranges@),
    ensures
        classes_sorted(s.push(c)),
{
    assert forall|k: int| 0 <= k < s.push(c).len() implies ranges_sorted(#[trigger] s.push(c)[k].ranges@) by {
        if k < s.len() {
            assert(s.push(c)[k] == s[k]);
        }
    }
}

/// Each class's ranges, of classes with [`classes_sorted`].
pub(crate) proof fn lemma_classes_sorted_at(s: Seq<Class>, k: int)
    requires
        classes_sorted(s),
        0 <= k < s.len(),
    ensures
        ranges_sorted(s[k].ranges@),
{
}

/// Classes with no range ([`crate::compile::subset::plain_classes`], the
/// direct emits') have [`classes_sorted`].
pub(crate) proof fn lemma_classes_sorted_rangeless(s: Seq<Class>)
    requires
        forall|k: int| 0 <= k < s.len() ==> (#[trigger] s[k]).ranges@.len() == 0,
    ensures
        classes_sorted(s),
{
    assert forall|k: int| 0 <= k < s.len() implies ranges_sorted(#[trigger] s[k].ranges@) by {
        assert(s[k].ranges@.len() == 0);
    }
}

/// Whether `ranges` are sorted and apart ([`ranges_sorted`]): one round
/// per range (PW8). It runs only on [`verify`]'s path, for programs not
/// built by the compiler, whose classes `compile::compile` proves sorted
/// ([`classes_sorted`], #2335), and in the tests.
fn sorted_counted(ranges: &[(u32, u32)], Tracked(m): Tracked<&mut Meter>) -> (r: bool)
    ensures
        r ==> ranges_sorted(ranges@),
        final(m).n <= old(m).n + ranges@.len(),
{
    let ghost n0 = m.n;
    let mut k: usize = 0;
    while k < ranges.len()
        invariant
            k <= ranges@.len(),
            n0 == old(m).n,
            m.n == n0 + k,
            forall|i: int| 0 <= i < k ==> (#[trigger] ranges@[i]).0 <= ranges@[i].1,
            forall|i: int, j: int| 0 <= i < j < k ==> (#[trigger] ranges@[i]).1 < (#[trigger] ranges@[j]).0,
        decreases ranges@.len() - k,
    {
        proof {
            m.n = m.n + 1;
        }
        let (lo, hi) = ranges[k];
        if lo > hi {
            return false;
        }
        if k > 0 && ranges[k - 1].1 >= lo {
            return false;
        }
        proof {
            assert forall|i: int, j: int| 0 <= i < j < k + 1 implies (#[trigger] ranges@[i]).1 < (#[trigger] ranges@[j]).0 by {
                if j == k && i < k - 1 {
                    assert(ranges@[i].1 < ranges@[k - 1].0);
                    assert(ranges@[k - 1].0 <= ranges@[k - 1].1);
                }
            }
        }
        k += 1;
    }
    true
}

/// [`sorted_counted`], for the tests.
#[cfg(test)]
fn ranges_sorted_exec(ranges: &[(u32, u32)]) -> (r: bool)
    ensures
        r ==> ranges_sorted(ranges@),
{
    let tracked mut m = Meter { n: 0 };
    sorted_counted(ranges, Tracked(&mut m))
}

/// Above this many ranges, `Machine::class_has` searches a class whose
/// ranges are sorted ([`ranges_search`]) instead of scanning them; at or
/// below it the scan, with no table lookup, is as fast. Measured on
/// x86-64 (#2071), with the search out of line: it was behind by 33% at
/// three ranges in the 16-bit library's run loop and by 9% at three and
/// four in UTF-8's per-character step, which looks the table up, even
/// from five to six, and ahead from seven on.
pub(crate) const SEARCH_ABOVE: usize = 6;

/// Whether `c` is in one of the sorted `ranges` ([`in_ranges`]), by a
/// binary search on the ranges' ends, and the ranges it read: at most
/// `log2(len) + 1` (`2^(probes - 1) <= len`), where a scan reads up to
/// all of them (#2071). Inlined into `Machine::class_search`, which is
/// out of line.
#[inline(always)]
pub(crate) fn ranges_search(ranges: &[(u32, u32)], c: u32) -> (r: (bool, u32))
    requires
        ranges_sorted(ranges@),
    ensures
        r.0 == in_ranges(ranges@, c),
        r.1 == 0 || vstd::arithmetic::power2::pow2((r.1 - 1) as nat) <= ranges@.len(),
{
    let n = ranges.len();
    let mut lo: usize = 0;
    let mut hi: usize = n;
    let mut probes: u32 = 0;
    proof {
        vstd::arithmetic::power2::lemma2_to64();
    }
    // Every range before `lo` ends below `c`; every range from `hi` on
    // ends at `c` or above. The range left, times `2^probes`, is within
    // `n`, and the last probe was of a range at least one wide.
    while lo < hi
        invariant
            lo <= hi <= n == ranges@.len(),
            ranges_sorted(ranges@),
            forall|i: int| 0 <= i < lo ==> (#[trigger] ranges@[i]).1 < c,
            forall|i: int| hi <= i < ranges@.len() ==> (#[trigger] ranges@[i]).1 >= c,
            probes <= 64,
            (hi - lo) * vstd::arithmetic::power2::pow2(probes as nat) <= n,
            probes == 0 || vstd::arithmetic::power2::pow2((probes - 1) as nat) <= n,
            vstd::arithmetic::power2::pow2(64) == 0x1_0000_0000_0000_0000,
        decreases hi - lo,
    {
        let ghost (lo0, hi0, p0) = (lo as int, hi as int, probes as nat);
        proof {
            // A range left means `2^probes <= n < 2^64`.
            let p = vstd::arithmetic::power2::pow2(p0);
            assert(p <= (hi - lo) * p) by (nonlinear_arith)
                requires
                    1 <= hi - lo,
                    0 <= p;
            if probes == 64 {
                assert(false);
            }
        }
        let mid = lo + (hi - lo) / 2;
        probes += 1;
        if ranges[mid].1 < c {
            proof {
                assert forall|i: int| 0 <= i < mid + 1 implies (#[trigger] ranges@[i]).1 < c by {
                    if i < mid {
                        assert(ranges@[i].1 < ranges@[mid as int].0);
                    }
                }
            }
            lo = mid + 1;
        } else {
            proof {
                assert forall|i: int| mid <= i < ranges@.len() implies (#[trigger] ranges@[i]).1 >= c by {
                    if i > mid {
                        assert(ranges@[mid as int].1 < ranges@[i].0);
                    }
                }
            }
            hi = mid;
        }
        proof {
            // The range left is at most half the range before.
            let p = vstd::arithmetic::power2::pow2(p0);
            vstd::arithmetic::power2::lemma_pow2_unfold(p0 + 1);
            let w = (hi - lo) as int;
            assert(2 * w <= hi0 - lo0);
            assert(w * (2 * p) <= n) by (nonlinear_arith)
                requires
                    2 * w <= hi0 - lo0,
                    (hi0 - lo0) * p <= n,
                    0 <= w,
                    0 <= p;
            assert(probes - 1 == p0);
        }
    }
    let hit = lo < ranges.len() && ranges[lo].0 <= c;
    proof {
        if hit {
            assert(ranges@[lo as int].0 <= c && c <= ranges@[lo as int].1);
        } else {
            assert forall|i: int| 0 <= i < ranges@.len() implies !(#[trigger] ranges@[i].0 <= c && c <= ranges@[i].1) by {
                if i > lo {
                    assert(ranges@[lo as int].1 < ranges@[i].0);
                }
            }
        }
    }
    (hit, probes)
}

/// A table that says its class's ranges are sorted is right
/// ([`tables_hold`]).
pub(crate) proof fn lemma_table_sorted<U>(p: &Program<U>, tables: Seq<ClassTable>, t: int)
    requires
        tables_hold(p, tables),
        0 <= t < tables.len(),
    ensures
        tables[t].class < p.classes@.len(),
        tables[t].sorted ==> ranges_sorted(p.classes@[tables[t].class as int].ranges@),
{
}

/// Every class a `RepeatOne` below `end` repeats ([`repeats_class`]) has
/// a table, unless one of its property operands does not convert
/// ([`low_defined`]), which `class_has` reports when matching reaches it.
/// [`runs_cover`] is the same for the class runs.
spec fn tables_cover<U>(p: &Program<U>, tables: Seq<ClassTable>, end: int) -> bool {
    forall|pc: int, i: u32|
        pc < end && #[trigger] repeats_class(p, pc, i) && low_defined(p.classes@[i as int]) ==> exists|k: int|
            0 <= k < tables.len() && #[trigger] tables[k].class == i
}

/// `pc` holds a `RepeatOne` whose item is class `i`, which has ranges or
/// properties: what [`repeated_class`] finds.
spec fn repeats_class<U>(p: &Program<U>, pc: int, i: u32) -> bool {
    &&& 0 <= pc
    &&& pc + 1 < p.insts@.len()
    &&& p.insts@[pc] is RepeatOne
    &&& p.insts@[pc + 1] == Inst::Class(i)
    &&& i < p.classes@.len()
    &&& (p.classes@[i as int].ranges@.len() > 0 || p.classes@[i as int].props@.len() > 0)
}

/// Every property operand of `class` converts, so [`low_membership`]
/// gives it a table.
pub(crate) open spec fn low_defined(class: Class) -> bool {
    forall|k: int| 0 <= k < class.props@.len() ==> unicode::operand_ok(#[trigger] class.props@[k].prop)
}

/// The tables are sorted by class index. Ties are allowed: one table is
/// built per repeating `RepeatOne`, and nothing here makes two of them
/// name different classes.
spec fn tables_sorted(tables: Seq<ClassTable>) -> bool {
    forall|j: int, k: int| 0 <= j < k < tables.len() ==> #[trigger] tables[j].class <= #[trigger] tables[k].class
}

/// The one-unit repeats' indexes are strictly increasing, and each is a
/// `RepeatOne` followed by a [`run_item`].
spec fn runs_ok<U>(p: &Program<U>, runs: Seq<u32>) -> bool {
    &&& forall|j: int, k: int| 0 <= j < k < runs.len() ==> #[trigger] runs[j] < #[trigger] runs[k]
    &&& forall|k: int|
        0 <= k < runs.len() ==> {
            let pc = #[trigger] runs[k] as int;
            &&& pc + 1 < p.insts@.len()
            &&& p.insts@[pc] is RepeatOne
            &&& run_item(p.insts@[pc + 1])
        }
}

/// An item whose repeat has an entry in the run table (#316, #407): a
/// class, a character (caseless or not, negated or not), `.` and `\C`,
/// the one-character local items (`spec::unit_item`).
pub(crate) open spec fn run_item(i: Inst) -> bool {
    i is Class || i is Char || i is CharCaseless || i is NotChar || i is NotCharCaseless || i is Any || i is AnyUnit
        || i is AnyNotNewline
}

/// A `RepeatOne` followed by a [`run_item`] at `pc`, with `pc` a `u32`:
/// an instruction index [`VerifiedProgram::class_runs`] lists.
pub(crate) open spec fn class_run<U>(p: &Program<U>, pc: int) -> bool {
    &&& 0 <= pc <= u32::MAX
    &&& pc + 1 < p.insts@.len()
    &&& p.insts@[pc] is RepeatOne
    &&& run_item(p.insts@[pc + 1])
}

/// Every one-unit repeat below `end` is listed in `runs`.
pub(crate) open spec fn runs_cover<U>(p: &Program<U>, runs: Seq<u32>, end: int) -> bool {
    forall|pc: int| 0 <= pc < end && #[trigger] class_run(p, pc) ==> exists|k: int| 0 <= k < runs.len() && runs[k] == pc
}

/// A `RepeatOne` whose item is a [`run_item`] at `pc`, with `pc` as a
/// `u32`: an entry of [`VerifiedProgram::class_runs`]. No loop: one step
/// (PW8).
fn class_run_at<U>(prog: &Program<U>, pc: usize, Tracked(m): Tracked<&mut Meter>) -> (r: Option<u32>)
    ensures
        r matches Some(i) ==> i as int == pc as int && pc + 1 < prog.insts@.len()
            && prog.insts@[pc as int] is RepeatOne && run_item(prog.insts@[pc + 1]),
        r is None ==> !class_run(prog, pc as int),
        final(m).n == old(m).n + 1,
{
    proof {
        m.n = m.n + 1;
    }
    if pc >= prog.insts.len() || prog.insts.len() - pc < 2 {
        return None;
    }
    if matches!(prog.insts[pc], Inst::RepeatOne { .. }) && matches!(
        prog.insts[pc + 1],
        Inst::Class(_) | Inst::Char(_) | Inst::CharCaseless(..) | Inst::NotChar(_) | Inst::NotCharCaseless(..) | Inst::Any
            | Inst::AnyUnit | Inst::AnyNotNewline
    ) {
        u32::try_from(pc).ok()
    } else {
        None
    }
}

/// The number of class repeats ([`class_run_at`]): two steps per
/// instruction, the round and the call.
fn run_count<U>(prog: &Program<U>, Tracked(m): Tracked<&mut Meter>) -> usize
    ensures
        final(m).n == old(m).n + 2 * prog.insts@.len(),
{
    let mut n: usize = 0;
    let mut pc: usize = 0;
    while pc < prog.insts.len()
        invariant
            n <= pc,
            m.n == old(m).n + 2 * pc,
            pc <= prog.insts@.len(),
        decreases prog.insts@.len() - pc,
    {
        proof {
            m.n = m.n + 1;
        }
        if class_run_at(prog, pc, Tracked(m)).is_some() {
            n += 1;
        }
        pc += 1;
    }
    n
}

/// The class with ranges or properties that is the item of a `RepeatOne`
/// at `pc`, if there is one: a class `repeat_one` tests once per unit.
/// No loop: one step (PW8).
fn repeated_class<'a, U>(prog: &'a Program<U>, pc: usize, Tracked(m): Tracked<&mut Meter>) -> (r: Option<
    (u32, &'a Class),
>)
    ensures
        r matches Some((i, c)) ==> i < prog.classes@.len() && *c == prog.classes@[i as int],
        r matches Some((i, c)) ==> repeats_class(prog, pc as int, i),
        r is None ==> forall|i: u32| !repeats_class(prog, pc as int, i),
        final(m).n == old(m).n + 1,
{
    proof {
        m.n = m.n + 1;
    }
    // (One window of `prog.insts.windows(2).filter_map(..)`.)
    if pc >= prog.insts.len() || prog.insts.len() - pc < 2 {
        return None;
    }
    match (&prog.insts[pc], &prog.insts[pc + 1]) {
        (Inst::RepeatOne { .. }, Inst::Class(i)) => {
            let i = *i;
            match usize::try_from(i) {
                Ok(k) => match prog.classes.get(k) {
                    Some(c) => if !c.ranges.is_empty() || !c.props.is_empty() {
                        Some((i, c))
                    } else {
                        None
                    },
                    None => None,
                },
                Err(_) => None,
            }
        },
        _ => None,
    }
}

/// The class at `pc` with more than [`SEARCH_ABOVE`] ranges that no
/// `RepeatOne` repeats ([`lone_at`]), if there is one: a class the VM
/// tests one character at a time (`Machine::class_hit`), which gets a
/// table so that its ranges can be searched (#2336). No loop: one step
/// (PW8). Nested `if let`s, not a let chain, which Verus does not
/// support.
#[allow(clippy::collapsible_if)]
fn lone_class<'a, U>(prog: &'a Program<U>, pc: usize, Tracked(m): Tracked<&mut Meter>) -> (r: Option<(u32, &'a Class)>)
    ensures
        r matches Some((i, c)) ==> i < prog.classes@.len() && *c == prog.classes@[i as int],
        r matches Some((i, c)) ==> lone_at(prog, pc as int) == Some(*c) && prog.insts@[pc as int] == Inst::Class(i),
        r is None ==> lone_at(prog, pc as int) is None,
        final(m).n == old(m).n + 1,
{
    proof {
        m.n = m.n + 1;
    }
    if pc >= prog.insts.len() {
        return None;
    }
    if pc > 0 {
        if let Inst::RepeatOne { .. } = prog.insts[pc - 1] {
            return None;
        }
    }
    match prog.insts[pc] {
        Inst::Class(i) => match usize::try_from(i) {
            Ok(k) => match prog.classes.get(k) {
                Some(c) => if c.ranges.len() > SEARCH_ABOVE {
                    Some((i, c))
                } else {
                    None
                },
                None => None,
            },
            Err(_) => None,
        },
        _ => None,
    }
}

/// The number of repeated classes ([`repeated_class`]): two steps per
/// instruction, the round and the call.
fn repeated_count<U>(prog: &Program<U>, Tracked(m): Tracked<&mut Meter>) -> usize
    ensures
        final(m).n == old(m).n + 2 * prog.insts@.len(),
{
    let mut n: usize = 0;
    let mut pc: usize = 0;
    while pc < prog.insts.len()
        invariant
            n <= pc,
            m.n == old(m).n + 2 * pc,
            pc <= prog.insts@.len(),
        decreases prog.insts@.len() - pc,
    {
        proof {
            m.n = m.n + 1;
        }
        if repeated_class(prog, pc, Tracked(m)).is_some() {
            n += 1;
        }
        pc += 1;
    }
    n
}

/// The program's memoization plan (`memo::Plan::of(prog)`;
/// verus/theorems/MR1.md), its rounds counted (PW8).
#[inline(always)]
fn plan_of<U>(prog: &Program<U>, Tracked(m): Tracked<&mut Meter>) -> Plan
    ensures
        final(m).n <= old(m).n + memo::plan_bound(prog.insts@.len() as int, prog.regs as int),
{
    memo::Plan::of_counted(prog, Tracked(m))
}

/// The bytes a plan takes (`plan.size()`).
#[inline(always)]
fn plan_size(plan: &Plan) -> usize {
    plan.size()
}

/// Whether `c` is in one of `ranges`.
pub(crate) open spec fn in_ranges(ranges: Seq<(u32, u32)>, c: u32) -> bool {
    exists|i: int| 0 <= i < ranges.len() && #[trigger] ranges[i].0 <= c && c <= ranges[i].1
}

/// What vm/unicode.rs's `prop_holds` answers for `item` and `c`, when it
/// answers.
pub(crate) open spec fn prop_spec(item: ClassProp, c: u32) -> bool {
    unicode::prop_spec(item, c)
}

/// Whether `c` has one of `props`.
pub(crate) open spec fn in_props(props: Seq<ClassProp>, c: u32) -> bool {
    exists|i: int| 0 <= i < props.len() && #[trigger] prop_spec(props[i], c)
}

/// Whether `c` is in `class`: in its bitmap (below 256), one of its ranges
/// or one of its properties, inverted when it is negated. That is how
/// `Machine::class_has` decides it.
pub(crate) open spec fn class_member(class: Class, c: u32) -> bool {
    (class.has_bit(c) || in_ranges(class.ranges@, c) || in_props(class.props@, c)) != class.negated
}

/// Whether `c` (below 256) is in `class` ([`class_member`]).
pub(crate) open spec fn low_member(class: Class, c: u32) -> bool {
    class_member(class, c)
}

/// Bit `b & 7` of byte `b >> 3`.
pub(crate) open spec fn low_bit(bits: [u8; 32], b: u8) -> bool {
    bits[(b >> 3) as int] & (1u8 << (b & 7)) != 0
}

/// `low` is `class`'s membership below 256, as a plain bitmap.
pub(crate) open spec fn low_of(class: Class, low: Class) -> bool {
    &&& low.ranges@.len() == 0
    &&& low.props@.len() == 0
    &&& !low.negated
    &&& forall|b: u8| #[trigger] low_bit(low.bits, b) == low_member(class, b as u32)
}

/// The class tables an interpreter reads are their classes' membership
/// below 256 ([`tables_ok_for`]; verus/theorems/MR1.md).
pub(crate) closed spec fn tables_hold<U>(p: &Program<U>, tables: Seq<ClassTable>) -> bool {
    tables_ok_for(p, tables)
}

/// A verified program's class tables hold.
pub(crate) proof fn lemma_tables_hold<U>(v: &VerifiedProgram<U>)
    requires
        v.tables_ok(),
    ensures
        tables_hold(&v.program(), v.tables()),
{
}

/// A verified program's class repeats' indexes are strictly increasing
/// and list every class repeat (`runs_cover`), so `run_slot` finds each
/// class repeat whose index fits a `u32` (`exec::runs_listed`).
pub(crate) proof fn lemma_runs_listed<U>(v: &VerifiedProgram<U>)
    requires
        v.tables_ok(),
    ensures
        super::exec::runs_listed(&v.program(), v.runs()),
{
}

/// Table `t`'s bit for `c` (below 256) is `c`'s membership of the table's
/// class.
pub(crate) proof fn lemma_table_bit<U>(p: &Program<U>, tables: Seq<ClassTable>, t: int, c: u32)
    requires
        tables_hold(p, tables),
        0 <= t < tables.len(),
        c < 256,
    ensures
        tables[t].class < p.classes@.len(),
        tables[t].low.has_bit(c) == class_member(p.classes@[tables[t].class as int], c),
{
    let low = tables[t].low;
    let d = c as u8;
    assert(low_bit(low.bits, d) == low_member(p.classes@[tables[t].class as int], d as u32));
    assert((d >> 3u8) as u32 == c >> 3u32 && (d & 7u8) as u32 == c & 7u32) by (bit_vector)
        requires
            d == c as u8,
            c < 256u32,
    ;
    let x = low.bits[(c >> 3) as int];
    assert(x & (1u8 << (d & 7u8)) == x & (1u8 << (c & 7u32))) by (bit_vector)
        requires
            (d & 7u8) as u32 == c & 7u32,
    ;
}

/// A class's bitmap bit for `c` (below 256) is [`low_bit`]'s.
pub(crate) proof fn lemma_has_bit(class: Class, c: u32)
    requires
        c < 256,
    ensures
        class.has_bit(c) == low_bit(class.bits, c as u8),
{
    let d = c as u8;
    assert((d >> 3u8) as u32 == c >> 3u32 && (d & 7u8) as u32 == c & 7u32) by (bit_vector)
        requires
            d == c as u8,
            c < 256u32,
    ;
    let x = class.bits[(c >> 3) as int];
    assert(x & (1u8 << (d & 7u8)) == x & (1u8 << (c & 7u32))) by (bit_vector)
        requires
            (d & 7u8) as u32 == c & 7u32,
    ;
}

/// A class with only a bitmap (no ranges, no properties, not negated) has
/// `c` (below 256) exactly when its bitmap's bit for it is set
/// ([`low_bit`]).
pub(crate) proof fn lemma_bitmap_member(class: Class, c: u32)
    requires
        class.ranges@.len() == 0,
        class.props@.len() == 0,
        !class.negated,
        c < 256,
    ensures
        class_member(class, c) == low_bit(class.bits, c as u8),
{
    lemma_has_bit(class, c);
    assert(!in_ranges(class.ranges@, c));
    assert(!in_props(class.props@, c));
}

/// vm/unicode.rs's `prop_holds` (VU1), one step (PW8): no loop (the
/// operand's conversion, a `match` per kind, and `has_property`'s
/// two-stage table lookup and bit tests; theorems/PW8.md, "The O(1)
/// calls").
#[inline(always)]
fn prop_holds(item: &ClassProp, c: u32, Tracked(m): Tracked<&mut Meter>) -> (r: Result<bool, i32>)
    ensures
        r matches Ok(b) ==> b == prop_spec(*item, c),
        r is Err ==> !unicode::operand_ok(item.prop),
        final(m).n == old(m).n + 1,
{
    proof {
        m.n = m.n + 1;
    }
    unicode::prop_holds(item, c)
}

/// vm/unicode.rs's `operand_known`, one step (PW8): no loop (a `match`
/// per kind and the generated `from_u8`s, each a `match`).
#[inline(always)]
fn operand_known_counted(p: super::prog::Property, Tracked(m): Tracked<&mut Meter>) -> (r: bool)
    ensures
        r == unicode::operand_ok(p),
        final(m).n == old(m).n + 1,
{
    proof {
        m.n = m.n + 1;
    }
    unicode::operand_known(p)
}

/// [`set_low_bit`], one step (PW8).
#[inline(always)]
fn set_low_bit_counted(bits: &mut [u8; 32], b: u8, Tracked(m): Tracked<&mut Meter>)
    ensures
        low_bit(*final(bits), b),
        forall|d: u8| d != b ==> low_bit(*final(bits), d) == low_bit(*old(bits), d),
        final(m).n == old(m).n + 1,
{
    proof {
        m.n = m.n + 1;
    }
    set_low_bit(bits, b)
}

/// `crate::budget::reserve_one`, one step (PW8): a capacity compare,
/// and the allocation, which PW8 does not count.
#[inline(always)]
fn reserve_one_counted<T>(v: &mut Vec<T>, Tracked(m): Tracked<&mut Meter>) -> (r: Result<(), i32>)
    ensures
        final(v)@ == old(v)@,
        r is Ok ==> final(v)@.len() < crate::budget::spec_capacity(final(v)),
        r is Err ==> r == Err::<(), i32>(codes::ERROR_NOMEMORY),
        final(m).n == old(m).n + 1,
{
    proof {
        m.n = m.n + 1;
    }
    crate::budget::reserve_one(v)
}

/// [`vec_try_reserve_exact`], one step (PW8): the allocation, which PW8
/// does not count, and nothing else.
#[inline(always)]
fn reserve_exact_counted<T>(v: &mut Vec<T>, n: usize, Tracked(m): Tracked<&mut Meter>) -> (r: Result<
    (),
    std::collections::TryReserveError,
>)
    ensures
        final(v)@ == old(v)@,
        r is Ok ==> crate::budget::spec_capacity(final(v)) >= old(v)@.len() + n,
        final(m).n == old(m).n + 1,
{
    proof {
        m.n = m.n + 1;
    }
    vec_try_reserve_exact(v, n)
}

/// Sets bit `b & 7` of byte `b >> 3` of `bits`, and no other.
pub(crate) fn set_low_bit(bits: &mut [u8; 32], b: u8)
    ensures
        low_bit(*final(bits), b),
        forall|d: u8| d != b ==> low_bit(*final(bits), d) == low_bit(*old(bits), d),
{
    proof {
        assert(b >> 3u8 < 32u8) by (bit_vector);
        assert(b & 7u8 < 8u8) by (bit_vector);
    }
    bits[usize::from(b >> 3)] |= 1 << (b & 7);
    proof {
        let x = old(bits)[(b >> 3) as int];
        assert((x | (1u8 << (b & 7u8))) & (1u8 << (b & 7u8)) != 0u8) by (bit_vector);
        assert forall|d: u8| d != b implies low_bit(*final(bits), d) == low_bit(*old(bits), d) by {
            if d >> 3u8 == b >> 3u8 {
                assert((x | (1u8 << (b & 7u8))) & (1u8 << (d & 7u8)) == x & (1u8 << (d & 7u8))) by (bit_vector)
                    requires
                        d >> 3u8 == b >> 3u8,
                        d != b,
                ;
            }
        }
    }
}

/// Each property item met so far, by its [`prop_key`], with
/// [`prop_low`]'s answer for it. A program can repeat the same few
/// properties in many classes, and there are only [`prop_keys()`] distinct
/// keys, so the list holds at most that many (PW8).
pub(crate) type PropTables = Vec<(u16, [u8; 32])>;

/// The property items' keys ([`prop_key`]): 256 values for each of the six
/// kinds with a value, one for each of the seven without, each negated or
/// not.
pub(crate) open spec fn prop_keys() -> int {
    3086
}

/// Where [`prop_key_spec`] puts a kind: 256 keys from here for a kind with
/// a value, one for a kind without.
pub(crate) open spec fn kind_base(k: PropKind) -> int {
    match k {
        PropKind::GeneralCategory => 0,
        PropKind::Category => 256,
        PropKind::Script => 512,
        PropKind::ScriptExtensions => 768,
        PropKind::BidiClass => 1024,
        PropKind::Binary => 1280,
        PropKind::Any => 1536,
        PropKind::LetterCased => 1537,
        PropKind::Xan => 1538,
        PropKind::Xps => 1539,
        PropKind::Xsp => 1540,
        PropKind::Xwd => 1541,
        PropKind::Xuc => 1542,
    }
}

/// A property item's key: its kind, its value when the kind has one (the
/// others' operand does not read it, [`unicode::operand`]), and whether it
/// is negated.
pub(crate) open spec fn prop_key_spec(item: ClassProp) -> int {
    let b = kind_base(item.prop.kind);
    let v = if b < 1536 {
        item.prop.value as int
    } else {
        0
    };
    2 * (b + v) + if item.negated {
        1int
    } else {
        0
    }
}

/// The kind [`kind_base`] puts at `b`.
pub(crate) open spec fn kind_at(b: int) -> PropKind {
    if b < 256 {
        PropKind::GeneralCategory
    } else if b < 512 {
        PropKind::Category
    } else if b < 768 {
        PropKind::Script
    } else if b < 1024 {
        PropKind::ScriptExtensions
    } else if b < 1280 {
        PropKind::BidiClass
    } else if b < 1536 {
        PropKind::Binary
    } else if b == 1536 {
        PropKind::Any
    } else if b == 1537 {
        PropKind::LetterCased
    } else if b == 1538 {
        PropKind::Xan
    } else if b == 1539 {
        PropKind::Xps
    } else if b == 1540 {
        PropKind::Xsp
    } else if b == 1541 {
        PropKind::Xwd
    } else {
        PropKind::Xuc
    }
}

/// The item a key stands for (one of them, for a kind without a value).
pub(crate) open spec fn key_item(key: int) -> ClassProp {
    let x = key / 2;
    let value = if x < 1536 {
        (x % 256) as u16
    } else {
        0u16
    };
    ClassProp { prop: super::prog::Property { kind: kind_at(x), value }, negated: key % 2 == 1 }
}

/// An item with an operand that converts has the values its key's item
/// has.
proof fn lemma_key_item(item: ClassProp)
    requires
        unicode::operand_ok(item.prop),
    ensures
        0 <= prop_key_spec(item) < prop_keys(),
        forall|c: u32| #[trigger] prop_spec(item, c) == prop_spec(key_item(prop_key_spec(item)), c),
{
    let kind = item.prop.kind;
    assert(kind_base(kind) < 1536 ==> item.prop.value < 256);
    lemma_key_arith(item);
    let k = key_item(prop_key_spec(item));
    if kind_base(kind) >= 1536 {
        assert(unicode::operand(k.prop) == unicode::operand(item.prop));
    }
}

/// [`key_item`] undoes [`prop_key_spec`]: the same kind and negation,
/// and the same value for a kind with one.
proof fn lemma_key_arith(item: ClassProp)
    requires
        kind_base(item.prop.kind) < 1536 ==> item.prop.value < 256,
    ensures
        0 <= prop_key_spec(item) < prop_keys(),
        key_item(prop_key_spec(item)).negated == item.negated,
        key_item(prop_key_spec(item)).prop.kind == item.prop.kind,
        kind_base(item.prop.kind) < 1536 ==> key_item(prop_key_spec(item)).prop == item.prop,
{
    let b = kind_base(item.prop.kind);
    let kind = item.prop.kind;
    let has_value = b < 1536;
    let v: int = if has_value {
        item.prop.value as int
    } else {
        0
    };
    let e: int = if item.negated {
        1
    } else {
        0
    };
    let key = prop_key_spec(item);
    assert(key / 2 == b + v && key % 2 == e);
    let k = key_item(key);
    assert(k.negated == item.negated);
    if has_value {
        assert(kind_at(b + v) == kind && (b + v) % 256 == v);
        assert(k.prop == item.prop);
    } else {
        assert(kind_at(b + v) == kind);
    }
}

/// [`prop_key_spec`], computed.
/// No loop: one step (PW8).
fn prop_key(item: &ClassProp, Tracked(m): Tracked<&mut Meter>) -> (r: u16)
    requires
        unicode::operand_ok(item.prop),
    ensures
        r as int == prop_key_spec(*item),
        final(m).n == old(m).n + 1,
{
    proof {
        m.n = m.n + 1;
    }
    let base: u16 = match item.prop.kind {
        PropKind::GeneralCategory => 0,
        PropKind::Category => 256,
        PropKind::Script => 512,
        PropKind::ScriptExtensions => 768,
        PropKind::BidiClass => 1024,
        PropKind::Binary => 1280,
        PropKind::Any => 1536,
        PropKind::LetterCased => 1537,
        PropKind::Xan => 1538,
        PropKind::Xps => 1539,
        PropKind::Xsp => 1540,
        PropKind::Xwd => 1541,
        PropKind::Xuc => 1542,
    };
    // The kinds with a value take one below 256 (`operand_ok`).
    let v: u16 = if base < 1536 {
        item.prop.value
    } else {
        0
    };
    2 * (base + v) + if item.negated {
        1
    } else {
        0
    }
}

/// Every key in `seen` is a [`prop_key`] and is there once, and every
/// answer is right: the values below 256 with the key's property.
pub(crate) open spec fn seen_ok(seen: Seq<(u16, [u8; 32])>) -> bool {
    &&& forall|i: int, j: int|
        0 <= i < seen.len() && 0 <= j < seen.len() && i != j ==> (#[trigger] seen[i]).0 != (#[trigger] seen[j]).0
    &&& forall|k: int| 0 <= k < seen.len() ==> ((#[trigger] seen[k]).0 as int) < prop_keys()
    &&& forall|k: int, b: u8|
        0 <= k < seen.len() ==> #[trigger] low_bit(seen[k].1, b) == prop_spec(key_item(seen[k].0 as int), b as u32)
}

/// The items met so far are at most [`prop_keys()`]: their keys are
/// distinct and below it.
proof fn lemma_seen_len(seen: Seq<(u16, [u8; 32])>)
    requires
        seen_ok(seen),
    ensures
        seen.len() <= prop_keys(),
{
    let n = prop_keys() as int;
    let m = seen.map_values(|e: (u16, [u8; 32])| e.0 as int);
    assert(m.no_duplicates()) by {
        assert forall|x: int, y: int| 0 <= x < m.len() && 0 <= y < m.len() && x != y implies m[x] != m[y] by {
            assert(seen[x].0 != seen[y].0);
        }
    }
    m.unique_seq_to_set();
    let r = vstd::set_lib::set_int_range(0, n);
    vstd::set_lib::lemma_int_range(0, n);
    assert(m.to_set().subset_of(r)) by {
        assert forall|v: int| #[trigger] m.to_set().contains(v) implies r.contains(v) by {
            let k = choose|k: int| 0 <= k < m.len() && m[k] == v;
            assert((seen[k].0 as int) < prop_keys());
        }
    }
    vstd::set_lib::lemma_len_subset(m.to_set(), r);
}

/// The values below 256 that have the property item, as a bitmap; `None`
/// when its operand does not convert. Each distinct key is evaluated once.
/// Its rounds (PW8): one per item met so far (at most [`prop_keys()`]) and
/// 256, one per value, with a step for each call it makes
/// ([`prop_low_cost`]).
fn prop_low(item: &ClassProp, seen: &mut PropTables, Tracked(m): Tracked<&mut Meter>) -> (r: Result<
    Option<[u8; 32]>,
    VerifyError,
>)
    requires
        seen_ok(old(seen)@),
    ensures
        seen_ok(final(seen)@),
        r matches Ok(Some(bits)) ==> forall|b: u8| #[trigger] low_bit(bits, b) == prop_spec(*item, b as u32),
        r matches Ok(None) ==> !unicode::operand_ok(item.prop),
        r matches Err(e) ==> e == no_memory_spec(),
        final(m).n <= old(m).n + prop_low_cost(),
{
    if !operand_known_counted(item.prop, Tracked(m)) {
        return Ok(None);
    }
    let key = prop_key(item, Tracked(m));
    proof {
        lemma_key_item(*item);
        lemma_seen_len(seen@);
    }
    // (A `seen.iter().find(|(p, _)| *p == key)`.)
    let mut k: usize = 0;
    while k < seen.len()
        invariant
            seen_ok(seen@),
            seen@ == old(seen)@,
            m.n == old(m).n + 2 + k,
            k <= seen@.len(),
            seen@.len() <= prop_keys(),
            forall|i: int| 0 <= i < k ==> (#[trigger] seen@[i]).0 != key,
            unicode::operand_ok(item.prop),
            key as int == prop_key_spec(*item),
            (key as int) < prop_keys(),
            forall|c: u32| #[trigger] prop_spec(*item, c) == prop_spec(key_item(key as int), c),
        decreases seen@.len() - k,
    {
        proof {
            m.n = m.n + 1;
        }
        if seen[k].0 == key {
            proof {
                assert forall|b: u8| #[trigger] low_bit(seen@[k as int].1, b) == prop_spec(*item, b as u32) by {
                    assert(low_bit(seen@[k as int].1, b) == prop_spec(key_item(seen@[k as int].0 as int), b as u32));
                    assert(prop_spec(*item, b as u32) == prop_spec(key_item(key as int), b as u32));
                }
            }
            return Ok(Some(seen[k].1));
        }
        k += 1;
    }
    let mut bits = [0u8; 32];
    proof {
        assert forall|d: u8| !#[trigger] low_bit(bits, d) by {
            assert(d >> 3u8 < 32u8) by (bit_vector);
            assert(bits[(d >> 3u8) as int] == 0u8);
            assert(0u8 & (1u8 << (d & 7u8)) == 0u8) by (bit_vector);
        }
    }
    let mut converts = true;
    // (A `for b in 0u8..=255` loop.)
    let mut b: u8 = 0;
    loop
        invariant_except_break
            forall|d: u8| d >= b ==> !#[trigger] low_bit(bits, d),
            m.n <= old(m).n + 2 + seen@.len() + 3 * b,
        invariant
            converts ==> forall|d: u8| d < b ==> #[trigger] low_bit(bits, d) == prop_spec(*item, d as u32),
            !converts ==> !unicode::operand_ok(item.prop),
            seen@ == old(seen)@,
            seen_ok(seen@),
            seen@.len() <= prop_keys(),
            forall|i: int| 0 <= i < seen@.len() ==> (#[trigger] seen@[i]).0 != key,
            forall|c: u32| #[trigger] prop_spec(*item, c) == prop_spec(key_item(key as int), c),
            (key as int) < prop_keys(),
        ensures
            converts ==> forall|d: u8| #[trigger] low_bit(bits, d) == prop_spec(*item, d as u32),
            !converts ==> !unicode::operand_ok(item.prop),
            m.n <= old(m).n + 2 + seen@.len() + 768,
        decreases 255 - b,
    {
        proof {
            m.n = m.n + 1;
        }
        match prop_holds(item, b as u32, Tracked(m)) {
            Ok(true) => set_low_bit_counted(&mut bits, b, Tracked(m)),
            Ok(false) => {},
            Err(_) => {
                converts = false;
                break;
            },
        }
        if b == 255 {
            break;
        }
        b += 1;
    }
    // (`prop_holds` fails only for an operand that does not convert,
    // which returned above.)
    if !converts {
        return Ok(None);
    }
    if reserve_one_counted(seen, Tracked(m)).is_err() {
        return Err(no_memory());
    }
    crate::budget::push_within(seen, (key, bits));
    proof {
        let s = seen@;
        let o = old(seen)@;
        assert forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s.len() && i != j implies (#[trigger] s[i]).0 != (#[trigger] s[j]).0 by {
            if i < o.len() && j < o.len() {
                assert(s[i] == o[i] && s[j] == o[j]);
            } else if i < o.len() {
                assert(s[i] == o[i]);
            } else {
                assert(s[j] == o[j]);
            }
        }
        assert forall|k: int| 0 <= k < s.len() implies ((#[trigger] s[k]).0 as int) < prop_keys() by {
            if k < o.len() {
                assert(s[k] == o[k]);
            }
        }
        assert forall|k: int, d: u8| 0 <= k < s.len() implies #[trigger] low_bit(s[k].1, d) == prop_spec(key_item(s[k].0 as int), d as u32) by {
            if k < o.len() {
                assert(s[k] == o[k]);
            }
        }
    }
    Ok(Some(bits))
}

/// `x | y`'s bits are `x`'s and `y`'s.
proof fn lemma_or_bit(x: [u8; 32], y: [u8; 32], z: [u8; 32], d: u8)
    requires
        forall|j: int| 0 <= j < 32 ==> #[trigger] z[j] == x[j] | y[j],
    ensures
        low_bit(z, d) == (low_bit(x, d) || low_bit(y, d)),
{
    assert(d >> 3u8 < 32u8) by (bit_vector);
    let j = (d >> 3) as int;
    let (a, c) = (x[j], y[j]);
    assert(((a | c) & (1u8 << (d & 7u8)) != 0u8) == ((a & (1u8 << (d & 7u8)) != 0u8) || (c & (1u8 << (d & 7u8)) != 0u8))) by (bit_vector);
}

/// `!x`'s bits are `x`'s, inverted.
proof fn lemma_not_bit(x: [u8; 32], z: [u8; 32], d: u8)
    requires
        forall|j: int| 0 <= j < 32 ==> #[trigger] z[j] == !x[j],
    ensures
        low_bit(z, d) == !low_bit(x, d),
{
    assert(d >> 3u8 < 32u8) by (bit_vector);
    let j = (d >> 3) as int;
    let a = x[j];
    assert(((!a) & (1u8 << (d & 7u8)) != 0u8) == !(a & (1u8 << (d & 7u8)) != 0u8)) by (bit_vector);
}

/// Membership of `class` for every value below 256, as a class with only
/// a bitmap (not negated), decided as `Machine::class_has` decides it: the
/// bitmap, the ranges, then the properties, inverted when negated. `None`
/// when a property operand does not convert, which `class_has` reports
/// as an error when matching reaches it.
pub(crate) fn low_membership(class: &Class, seen: &mut PropTables) -> (r: Result<Option<Class>, VerifyError>)
    requires
        seen_ok(old(seen)@),
    ensures
        seen_ok(final(seen)@),
        r matches Ok(Some(low)) ==> low_of(*class, low),
        r matches Ok(None) ==> !low_defined(*class),
        r matches Err(e) ==> e == no_memory_spec(),
{
    let tracked mut m = Meter { n: 0 };
    low_membership_counted(class, seen, Tracked(&mut m))
}

/// [`low_membership`], its rounds counted (PW8): [`low_cost`], which
/// takes in each property's scan of the items met so far.
fn low_membership_counted(class: &Class, seen: &mut PropTables, Tracked(m): Tracked<&mut Meter>) -> (r: Result<
    Option<Class>,
    VerifyError,
>)
    requires
        seen_ok(old(seen)@),
    ensures
        seen_ok(final(seen)@),
        r matches Ok(Some(low)) ==> low_of(*class, low),
        r matches Ok(None) ==> !low_defined(*class),
        r matches Err(e) ==> e == no_memory_spec(),
        final(m).n <= old(m).n + low_cost(*class),
{
    let ghost n0 = m.n;
    let mut bits = class.bits;
    // The bitmap and the ranges so far: every value below 256 in the
    // bitmap or one of the first `k` ranges.
    let mut k: usize = 0;
    while k < class.ranges.len()
        invariant
            k <= class.ranges@.len(),
            forall|d: u8| #[trigger] low_bit(bits, d) == (class.has_bit(d as u32) || exists|i: int| 0 <= i < k && #[trigger] class.ranges@[i].0 <= d as u32 && d as u32 <= class.ranges@[i].1),
            m.n <= n0 + 513 * k,
        decreases class.ranges@.len() - k,
    {
        proof {
            m.n = m.n + 1;
        }
        let ghost nk = m.n;
        let (lo, hi) = class.ranges[k];
        // Each range clipped to 0..=255.
        if let Ok(lo) = u8::try_from(lo) {
            let hi = u8::try_from(hi).unwrap_or(u8::MAX);
            if lo <= hi {
                let mut b: u8 = lo;
                loop
                    invariant_except_break
                        lo <= b <= hi,
                        forall|d: u8| #[trigger] low_bit(bits, d) == (class.has_bit(d as u32) || (exists|i: int| 0 <= i < k && #[trigger] class.ranges@[i].0 <= d as u32 && d as u32 <= class.ranges@[i].1) || (lo <= d < b)),
                        m.n == nk + 2 * (b - lo),
                    ensures
                        forall|d: u8| #[trigger] low_bit(bits, d) == (class.has_bit(d as u32) || (exists|i: int| 0 <= i < k && #[trigger] class.ranges@[i].0 <= d as u32 && d as u32 <= class.ranges@[i].1) || (lo <= d <= hi)),
                        m.n <= nk + 512,
                    decreases hi - b,
                {
                    proof {
                        m.n = m.n + 1;
                    }
                    set_low_bit_counted(&mut bits, b, Tracked(m));
                    if b == hi {
                        break;
                    }
                    // Below `hi`, so this does not wrap.
                    b = b.wrapping_add(1);
                }
            }
        }
        proof {
            assert forall|d: u8| #[trigger] low_bit(bits, d) == (class.has_bit(d as u32) || exists|i: int| 0 <= i < k + 1 && #[trigger] class.ranges@[i].0 <= d as u32 && d as u32 <= class.ranges@[i].1) by {
                if class.ranges@[k as int].0 <= d as u32 && d as u32 <= class.ranges@[k as int].1 {
                    assert(class.ranges@[k as int].0 <= d as u32 && d as u32 <= class.ranges@[k as int].1);
                }
            }
        }
        k += 1;
    }
    proof {
        assert forall|d: u8| #[trigger] low_bit(bits, d) == (class.has_bit(d as u32) || in_ranges(class.ranges@, d as u32)) by {}
    }
    // The properties: every value below 256 with one of the first `k`.
    let ghost nr = n0 + 513 * class.ranges@.len();
    let mut k: usize = 0;
    while k < class.props.len()
        invariant
            k <= class.props@.len(),
            seen_ok(seen@),
            forall|d: u8| #[trigger] low_bit(bits, d) == (class.has_bit(d as u32) || in_ranges(class.ranges@, d as u32) || exists|i: int| 0 <= i < k && #[trigger] prop_spec(class.props@[i], d as u32)),
            n0 == old(m).n,
            nr == n0 + 513 * class.ranges@.len(),
            m.n <= nr + 3890 * k,
        decreases class.props@.len() - k,
    {
        proof {
            m.n = m.n + 1;
        }
        let has = match prop_low(&class.props[k], seen, Tracked(m))? {
            Some(h) => h,
            None => return Ok(None),
        };
        let ghost before = bits;
        let ghost nj = m.n;
        let mut j: usize = 0;
        while j < 32
            invariant
                forall|i: int| 0 <= i < j ==> #[trigger] bits[i] == before[i] | has[i],
                forall|i: int| j <= i < 32 ==> #[trigger] bits[i] == before[i],
                j <= 32,
                m.n == nj + j,
            decreases 32 - j,
        {
            proof {
                m.n = m.n + 1;
            }
            bits[j] |= has[j];
            j += 1;
        }
        proof {
            assert forall|d: u8| #[trigger] low_bit(bits, d) == (class.has_bit(d as u32) || in_ranges(class.ranges@, d as u32) || exists|i: int| 0 <= i < k + 1 && #[trigger] prop_spec(class.props@[i], d as u32)) by {
                lemma_or_bit(before, has, bits, d);
                if prop_spec(class.props@[k as int], d as u32) {
                    assert(prop_spec(class.props@[k as int], d as u32));
                }
            }
        }
        k += 1;
    }
    if class.negated {
        let ghost before = bits;
        let ghost nj = m.n;
        let mut j: usize = 0;
        while j < 32
            invariant
                forall|i: int| 0 <= i < j ==> #[trigger] bits[i] == !before[i],
                forall|i: int| j <= i < 32 ==> #[trigger] bits[i] == before[i],
                j <= 32,
                m.n == nj + j,
            decreases 32 - j,
        {
            proof {
                m.n = m.n + 1;
            }
            bits[j] = !bits[j];
            j += 1;
        }
        proof {
            assert forall|d: u8| #[trigger] low_bit(bits, d) == !low_bit(before, d) by {
                lemma_not_bit(before, bits, d);
            }
        }
    }
    proof {
        assert forall|d: u8| #[trigger] low_bit(bits, d) == low_member(*class, d as u32) by {}
    }
    Ok(Some(Class { bits, ranges: Vec::new(), props: Vec::new(), negated: false, in_place: InPlace::Never, class_op: false }))
}

/// The error for memory that ran out ([`no_memory`]).
pub open spec fn no_memory_spec() -> VerifyError {
    VerifyError { code: codes::ERROR_HEAP_FAILED, pc: 0, reason: VerifyReason::NoMemory }
}

fn no_memory() -> (r: VerifyError)
    ensures
        r == no_memory_spec(),
{
    VerifyError {
        code: codes::ERROR_HEAP_FAILED,
        pc: 0,
        reason: VerifyReason::NoMemory,
    }
}

/// Sorts the tables by class index, a permutation (a heap sort, for
/// `tables.sort_unstable_by_key(|t| t.class)`). Tables that tie are for
/// the same class and so are equal, so the order is the standard
/// library's.
fn sort_tables(tables: &mut [ClassTable], Tracked(m): Tracked<&mut Meter>)
    ensures
        forall|k: int| 0 <= k < final(tables)@.len() ==> old(tables)@.contains(#[trigger] final(tables)@[k]),
        forall|k: int| 0 <= k < old(tables)@.len() ==> final(tables)@.contains(#[trigger] old(tables)@[k]),
        final(tables)@.len() == old(tables)@.len(),
        tables_sorted(final(tables)@),
        final(m).n <= old(m).n + cg_pcre2_syntax::sort::sort_bound(old(tables)@.len() as int),
{
    let ghost before = tables@;
    let tracked mut s = cg_pcre2_syntax::sort::Steps { n: 0 };
    cg_pcre2_syntax::sort::heap_sort_counted(&ByClass, tables, Tracked(&mut s));
    proof {
        m.n = m.n + s.n;
    }
    proof {
        assert forall|k: int| 0 <= k < before.len() implies tables@.contains(#[trigger] before[k]) by {
            let x = before[k];
            vstd::seq_lib::to_multiset_contains(before, x);
            vstd::seq_lib::to_multiset_contains(tables@, x);
        }
    }
}

/// Class tables by class index.
struct ByClass;

impl cg_pcre2_syntax::sort::Order<ClassTable> for ByClass {
    closed spec fn le(&self, a: ClassTable, b: ClassTable) -> bool {
        a.class <= b.class
    }

    proof fn lemma_total(&self, a: ClassTable, b: ClassTable) {
    }

    proof fn lemma_trans(&self, a: ClassTable, b: ClassTable, c: ClassTable) {
    }

    #[inline(always)]
    fn lt(&self, a: &ClassTable, b: &ClassTable) -> bool {
        a.class < b.class
    }
}

/// `v.try_reserve_exact(n)`, which leaves the elements as they are and on
/// success leaves room for `n` more (`crate::budget::try_reserve_exact`,
/// verus/theorems/HL2.md, S-vm12).
#[inline(always)]
pub(crate) fn vec_try_reserve_exact<T>(v: &mut Vec<T>, n: usize) -> (r: Result<(), std::collections::TryReserveError>)
    ensures
        final(v)@ == old(v)@,
        r is Ok ==> crate::budget::spec_capacity(final(v)) >= old(v)@.len() + n,
{
    crate::budget::try_reserve_exact(v, n)
}

/// A copy of `v`; `None` when memory runs out.
pub(crate) fn copy_vec<T: Copy>(v: &[T]) -> (r: Option<Vec<T>>)
    ensures
        r matches Some(w) ==> w@ == v@,
{
    let mut w: Vec<T> = Vec::new();
    if vec_try_reserve_exact(&mut w, v.len()).is_err() {
        return None;
    }
    // One copy into the room reserved, not a push per element.
    crate::budget::extend_within(&mut w, v);
    proof {
        assert(w@ =~= v@);
    }
    Some(w)
}

/// A copy of each of `v`'s vectors; `None` when memory runs out.
pub(crate) fn copy_vecs<T: Copy>(v: &[Vec<T>]) -> (r: Option<Vec<Vec<T>>>)
    ensures
        r matches Some(w) ==> w@.len() == v@.len() && forall|i: int| 0 <= i < v@.len() ==> (#[trigger] w@[i])@ == v@[i]@,
{
    let mut w: Vec<Vec<T>> = Vec::new();
    if vec_try_reserve_exact(&mut w, v.len()).is_err() {
        return None;
    }
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v@.len(),
            w@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] w@[j])@ == v@[j]@,
            crate::budget::spec_capacity(&w) >= v@.len(),
        decreases v@.len() - i,
    {
        let x = copy_vec(v[i].as_slice())?;
        crate::budget::push_within(&mut w, x);
        i += 1;
    }
    Some(w)
}

/// A copy of the class `c`; `None` when memory runs out.
pub(crate) fn copy_class(c: &Class) -> (r: Option<Class>)
    ensures
        r matches Some(d) ==> crate::compile::subset::same_class(*c, d),
{
    let ranges = copy_vec(c.ranges.as_slice())?;
    let props = copy_vec(c.props.as_slice())?;
    Some(Class { bits: c.bits, ranges, props, negated: c.negated, in_place: c.in_place, class_op: c.class_op })
}

/// A copy of the program `p`, for one with no names, group lists, caseless
/// sets, verb names or callouts and the default tables, as a direct emit's
/// is; `None` for any other, and when memory runs out.
fn copy_program<U: Copy>(p: &Program<U>) -> (r: Option<Program<U>>)
    ensures
        r matches Some(q) ==> crate::compile::subset::same_program(p, &q),
{
    if !p.names.is_empty() || !p.lists.is_empty() || !p.sets.is_empty() || !p.verb_names.is_empty() || !p.callouts.is_empty()
        || !p.tables.is_default()
    {
        return None;
    }
    let insts = copy_vec(p.insts.as_slice())?;
    let literals = copy_vecs(p.literals.as_slice())?;
    let mut classes: Vec<Class> = Vec::new();
    if vec_try_reserve_exact(&mut classes, p.classes.len()).is_err() {
        return None;
    }
    let mut i: usize = 0;
    while i < p.classes.len()
        invariant
            i <= p.classes@.len(),
            classes@.len() == i,
            forall|j: int| 0 <= j < i ==> crate::compile::subset::same_class(p.classes@[j], #[trigger] classes@[j]),
            crate::budget::spec_capacity(&classes) >= p.classes@.len(),
        decreases p.classes@.len() - i,
    {
        let c = copy_class(&p.classes[i])?;
        crate::budget::push_within(&mut classes, c);
        i += 1;
    }
    let q = Program {
        insts,
        captures: p.captures,
        regs: p.regs,
        names: Vec::new(),
        classes,
        literals,
        lists: Vec::new(),
        sets: Vec::new(),
        verb_names: Vec::new(),
        callouts: Vec::new(),
        utf: p.utf,
        ucp: p.ucp,
        newline: p.newline,
        bsr: p.bsr,
        compile_options: p.compile_options,
        extra_options: p.extra_options,
        tables: p.tables.copy(),
    };
    proof {
        assert(q.names@ =~= p.names@);
        assert(q.lists@ =~= p.lists@);
        assert(q.sets@ =~= p.sets@);
        assert(q.verb_names@ =~= p.verb_names@);
        assert(q.callouts@ =~= p.callouts@);
    }
    Some(q)
}

/// Drops `p`'s empty instruction room (#2539): the instructions copied
/// into a vector of their length, which the compiled pattern keeps in
/// place of the compiler's, which reserves one slot per IR node. When that
/// allocation fails, `p` is left as it is.
pub(crate) fn fit_insts<U>(p: &mut Program<U>)
    ensures
        final(p).insts@ == old(p).insts@,
        final(p).captures == old(p).captures,
        final(p).regs == old(p).regs,
        final(p).names == old(p).names,
        final(p).classes == old(p).classes,
        final(p).literals == old(p).literals,
        final(p).lists == old(p).lists,
        final(p).sets == old(p).sets,
        final(p).verb_names == old(p).verb_names,
        final(p).callouts == old(p).callouts,
        final(p).utf == old(p).utf,
        final(p).ucp == old(p).ucp,
        final(p).newline == old(p).newline,
        final(p).bsr == old(p).bsr,
        final(p).compile_options == old(p).compile_options,
        final(p).extra_options == old(p).extra_options,
        final(p).tables == old(p).tables,
{
    if p.insts.len() >= crate::budget::capacity(&p.insts) {
        return;
    }
    if let Some(w) = copy_vec(p.insts.as_slice()) {
        p.insts = w;
    }
}

/// [`fit_insts`]'s program is well formed, and fits its position
/// registers, as the one it was made from.
pub(crate) proof fn lemma_fit_insts<U>(p: &Program<U>, q: &Program<U>)
    requires
        wf(p),
        pos_regs_fit(p),
        q.insts@ == p.insts@,
        q.captures == p.captures,
        q.regs == p.regs,
        q.names == p.names,
        q.classes == p.classes,
        q.literals == p.literals,
        q.lists == p.lists,
        q.sets == p.sets,
        q.verb_names == p.verb_names,
        q.callouts == p.callouts,
        q.utf == p.utf,
        q.ucp == p.ucp,
        q.newline == p.newline,
        q.bsr == p.bsr,
        q.compile_options == p.compile_options,
        q.extra_options == p.extra_options,
        q.tables == p.tables,
    ensures
        wf(q),
        pos_regs_fit(q),
{
    assert(crate::compile::subset::same_program(p, q));
    lemma_same_wf(p, q);
    assert forall|i: int| 0 <= i < q.insts@.len() implies (#[trigger] q.insts@[i] matches Inst::Capture { reg, .. } ==> (reg as int)
        < q.insts@.len()) by {
        assert(p.insts@[i] == q.insts@[i]);
    }
    assert forall|i: int, j: int|
        0 <= i < q.insts@.len() && 0 <= j < q.insts@.len() && #[trigger] captures_into(q, i, j) implies forall|k: int|
        0 <= k < q.insts@.len() ==> !#[trigger] counts_into(q, k, j) by {
        assert(captures_into(p, i, j));
        assert forall|k: int| 0 <= k < q.insts@.len() implies !#[trigger] counts_into(q, k, j) by {
            assert(!counts_into(p, k, j));
        }
    }
}

/// A program the same as a well-formed one but in its side tables'
/// storage ([`copy_program`]) is well formed too, with the same
/// position-register tables, class runs and class tables.
proof fn lemma_same_wf<U>(p: &Program<U>, q: &Program<U>)
    requires
        crate::compile::subset::same_program(p, q),
        wf(p),
    ensures
        wf(q),
        forall|t: Seq<bool>| pos_regs_ok(p, t) ==> pos_regs_ok(q, t),
        forall|t: Seq<bool>| pos_regs_tight(p, t) ==> pos_regs_tight(q, t),
        forall|runs: Seq<u32>| runs_ok(p, runs) ==> runs_ok(q, runs),
        forall|runs: Seq<u32>, n: int| runs_cover(p, runs, n) ==> runs_cover(q, runs, n),
{
    assert forall|k: int, j: int| 0 <= k < q.classes@.len() && 0 <= j < q.classes@[k].ranges@.len() implies {
        let r = #[trigger] q.classes@[k].ranges@[j];
        r.0 <= r.1
    } by {
        assert(crate::compile::subset::same_class(p.classes@[k], q.classes@[k]));
        assert(p.classes@[k].ranges@[j] == q.classes@[k].ranges@[j]);
    }
    assert forall|k: int| 0 <= k < q.lists@.len() implies (#[trigger] q.lists@[k])@.len() > 0 by {
        assert(q.lists@[k] == p.lists@[k]);
    }
    assert forall|k: int| 0 <= k < q.names@.len() implies 1 <= (#[trigger] q.names@[k]).group <= q.captures by {
        assert(q.names@[k] == p.names@[k]);
    }
    assert(tables_ok(q));
    assert forall|pc: int| 0 <= pc < q.insts@.len() implies inst_ok(q, pc) by {
        assert(inst_ok(p, pc));
        if let Inst::Literal(i) = q.insts@[pc] {
            assert(p.literals@[i as int]@ == q.literals@[i as int]@);
        }
    }
    assert(wf_ranges(q));
    assert(balanced(q.insts@));
    assert forall|t: Seq<bool>| pos_regs_tight(p, t) implies pos_regs_tight(q, t) by {
        assert forall|r: int| 0 <= r < t.len() && #[trigger] t[r] implies exists|i: int| 0 <= i < q.insts@.len() && captures_into(q, i, r) by {
            let i = choose|i: int| 0 <= i < p.insts@.len() && captures_into(p, i, r);
            assert(captures_into(q, i, r));
        }
    }
    assert forall|runs: Seq<u32>, n: int| runs_cover(p, runs, n) implies runs_cover(q, runs, n) by {
        assert forall|pc: int| 0 <= pc < n && #[trigger] class_run(q, pc) implies exists|k: int| 0 <= k < runs.len() && runs[k] == pc by {
            assert(class_run(p, pc));
        }
    }
}

struct Checker<'p, U> {
    prog: &'p Program<U>,
    pc: usize,
}

/// The error [`Checker::fail`] returns.
spec fn err(pc: usize, reason: VerifyReason) -> VerifyError {
    VerifyError { code: codes::ERROR_INTERNAL, pc, reason }
}

impl<U> Checker<'_, U> {
    fn fail<T>(&self, reason: VerifyReason) -> (r: Result<T, VerifyError>)
        ensures
            r == Err::<T, VerifyError>(err(self.pc, reason)),
    {
        Err(VerifyError {
            code: codes::ERROR_INTERNAL,
            pc: self.pc,
            reason,
        })
    }

    fn target(&self, t: u32) -> (r: Result<(), VerifyError>)
        ensures
            r is Ok <==> target_ok(self.prog, t),
            r is Err ==> r->Err_0 == err(self.pc, VerifyReason::JumpOutOfRange),
    {
        match usize::try_from(t) {
            Ok(t) if t < self.prog.insts.len() => Ok(()),
            _ => self.fail(VerifyReason::JumpOutOfRange),
        }
    }

    fn group(&self, g: u32) -> (r: Result<(), VerifyError>)
        ensures
            r is Ok <==> group_ok(self.prog, g),
            r is Err ==> r->Err_0 == err(self.pc, VerifyReason::GroupOutOfRange),
    {
        if g <= self.prog.captures {
            Ok(())
        } else {
            self.fail(VerifyReason::GroupOutOfRange)
        }
    }

    fn reg(&self, r: u32) -> (res: Result<(), VerifyError>)
        ensures
            res is Ok <==> reg_ok(self.prog, r),
            res is Err ==> res->Err_0 == err(self.pc, VerifyReason::RegOutOfRange),
    {
        if r < self.prog.regs {
            Ok(())
        } else {
            self.fail(VerifyReason::RegOutOfRange)
        }
    }

    fn index(&self, i: u32, len: usize) -> (r: Result<(), VerifyError>)
        ensures
            r is Ok <==> i < len,
            r is Err ==> r->Err_0 == err(self.pc, VerifyReason::TableIndexOutOfRange),
    {
        match usize::try_from(i) {
            Ok(i) if i < len => Ok(()),
            _ => self.fail(VerifyReason::TableIndexOutOfRange),
        }
    }

    fn list(&self, i: u32) -> (r: Result<(), VerifyError>)
        ensures
            r is Ok <==> list_ok(self.prog, i),
            r is Err ==> r->Err_0.code == codes::ERROR_INTERNAL && r->Err_0.pc == self.pc,
    {
        self.index(i, self.prog.lists.len())?;
        let list = usize::try_from(i).ok().and_then(|i: usize| -> (r: Option<&Vec<u32>>)
            ensures
                r == (if i < self.prog.lists@.len() {
                    Some(&self.prog.lists@[i as int])
                } else {
                    None::<&Vec<u32>>
                }),
            { self.prog.lists.get(i) });
        if let Some(list) = list {
            let mut j: usize = 0;
            while j < list.len()
                invariant
                    list == &self.prog.lists@[i as int],
                    i < self.prog.lists@.len(),
                    j <= list@.len(),
                    forall|k: int| 0 <= k < j ==> group_ok(self.prog, #[trigger] list@[k]),
                decreases list@.len() - j,
            {
                self.group(list[j])?;
                j += 1;
            }
        }
        Ok(())
    }
}

/// Verifies a program; see the module documentation for the checks. A
/// program that passes also gets its memoization plan ([`memo::Plan`]).
pub fn verify<U>(prog: Program<U>) -> (r: Result<VerifiedProgram<U>, VerifyError>)
    ensures
        r matches Ok(v) ==> v.program() == prog && wf(&prog) && v.tables_ok(),
        r matches Err(e) ==> e.code == codes::ERROR_INTERNAL || e == no_memory_spec(),
        r matches Err(e) ==> e == no_memory_spec() || !wf(&prog) || !pos_regs_fit(&prog),
{
    check(&prog)?;
    let tracked mut m = Meter { n: 0 };
    side_tables(prog, true, false, Tracked(&mut m))
}

/// [`verify`] for a program the compiler built, which is well formed,
/// fits the position-register table and has its classes' ranges sorted
/// (`compile::compile`'s postcondition, T3; [`classes_sorted`], #2335).
/// The checks run only in debug builds, where the precondition
/// proves they find nothing wrong: `check` can still run out of memory
/// growing its `open` stack, and that error is passed on. Every build
/// gets the side tables, from the same
/// [`side_tables`] `verify` ends in, told the classes are sorted rather
/// than checking them ([`sorted_counted`]). The only error is running out of memory. `possess` is whether
/// the compile's optimization flags left auto-possessification on
/// (`pcre2_set_optimize`, which the program does not record) and within
/// upstream's call budget, which once spent leaves the repeats examined
/// after it unpossessed (`analysis::possess::run_width`), for the
/// decoded repeats' `declined` ([`declined_at`], #2240).
pub(crate) fn verify_compiled<U>(prog: Program<U>, possess: bool) -> (r: Result<VerifiedProgram<U>, VerifyError>)
    requires
        wf(&prog),
        pos_regs_fit(&prog),
        classes_sorted(prog.classes@),
    ensures
        r matches Ok(v) ==> v.program() == prog && v.tables_ok(),
        r matches Err(e) ==> e == no_memory_spec(),
{
    if cfg!(debug_assertions) {
        check(&prog)?;
    }
    let tracked mut m = Meter { n: 0 };
    side_tables(prog, possess, true, Tracked(&mut m))
}

/// `a * b`, closed so that the work bounds' loops see no product (PW8).
pub(crate) closed spec fn mul(a: int, b: int) -> int {
    a * b
}

/// [`mul`] by one more.
pub(crate) proof fn lemma_mul_step(a: int, b: int)
    ensures
        mul(a + 1, b) == mul(a, b) + b,
        mul(0, b) == 0,
{
    assert((a + 1) * b == a * b + b) by (nonlinear_arith);
}

/// [`mul`] grows with its first factor.
pub(crate) proof fn lemma_mul_le(a: int, c: int, b: int)
    requires
        0 <= a <= c,
        0 <= b,
    ensures
        0 <= mul(a, b) <= mul(c, b),
{
    assert(0 <= a * b <= c * b) by (nonlinear_arith)
        requires
            0 <= a <= c,
            0 <= b,
    ;
}

/// [`mul`] is the product.
pub(crate) proof fn lemma_mul_is(a: int, b: int)
    ensures
        mul(a, b) == a * b,
{
}

/// [`prop_low`]'s steps (PW8): the operand check and the key (one each),
/// the scan of at most [`prop_keys()`] items met so far, three for each
/// of the 256 values (the round, `prop_holds` and `set_low_bit`) and the
/// reservation.
pub(crate) open spec fn prop_low_cost() -> int {
    prop_keys() + 771
}

/// [`low_membership`]'s rounds for `class` (PW8): 513 per range (the
/// range and two for each of its at most 256 values, the round and
/// `set_low_bit`), 3890 per property (the property,
/// [`prop_low_cost`], and the 32 bytes it adds) and 32 for the
/// inversion.
pub(crate) open spec fn low_cost(c: Class) -> int {
    513 * c.ranges@.len() as int + 3890 * c.props@.len() as int + 32
}

/// A repeated class's table's rounds (PW8): [`low_cost`], and one per
/// range for [`sorted_counted`]'s check that the ranges are sorted
/// (#2071).
pub(crate) open spec fn class_cost(c: Class) -> int {
    low_cost(c) + c.ranges@.len() as int
}

/// The class a `RepeatOne` at `q` repeats, when its item is a class.
pub(crate) open spec fn rep_at<U>(p: &Program<U>, q: int) -> Option<Class> {
    if 0 <= q && q + 1 < p.insts@.len() && p.insts@[q] is RepeatOne {
        match p.insts@[q + 1] {
            Inst::Class(i) => if (i as int) < p.classes@.len() {
                Some(p.classes@[i as int])
            } else {
                None
            },
            _ => None,
        }
    } else {
        None
    }
}

/// The class at `q` that is no `RepeatOne`'s item and has more than
/// [`SEARCH_ABOVE`] ranges: a class `Machine::class_hit` tests one
/// character at a time, which gets a table so that it can be searched
/// (#2336). A repeated class has its table from its repeat ([`rep_at`]).
pub(crate) open spec fn lone_at<U>(p: &Program<U>, q: int) -> Option<Class> {
    if 0 <= q < p.insts@.len() && !(q > 0 && p.insts@[q - 1] is RepeatOne) {
        match p.insts@[q] {
            Inst::Class(i) => if (i as int) < p.classes@.len() && p.classes@[i as int].ranges@.len() > SEARCH_ABOVE {
                Some(p.classes@[i as int])
            } else {
                None
            },
            _ => None,
        }
    } else {
        None
    }
}

/// [`class_cost`] of each repeated class below `n`, one per repeat, and
/// of each class with a table of its own there ([`lone_at`], #2336).
pub(crate) open spec fn rep_cost<U>(p: &Program<U>, n: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        rep_cost(p, n - 1) + match rep_at(p, n - 1) {
            Some(c) => class_cost(c),
            None => 0,
        } + match lone_at(p, n - 1) {
            Some(c) => class_cost(c),
            None => 0,
        }
    }
}

/// [`rep_cost`] is non-negative and grows with `n`.
pub(crate) proof fn lemma_rep_mono<U>(p: &Program<U>, a: int, b: int)
    requires
        0 <= a <= b,
    ensures
        0 <= rep_cost(p, a) <= rep_cost(p, b),
    decreases b - a,
{
    if a < b {
        lemma_rep_mono(p, a, b - 1);
    } else {
        lemma_rep_nonneg(p, a);
    }
}

proof fn lemma_rep_nonneg<U>(p: &Program<U>, n: int)
    ensures
        0 <= rep_cost(p, n),
    decreases n,
{
    if n > 0 {
        lemma_rep_nonneg(p, n - 1);
    }
}

/// The side tables' work bound (PW8, verus/theorems/PW8.md), for `L`
/// instructions: nine scans of the instructions with the calls their
/// rounds make (16 steps per instruction) and four reservations, each
/// repeated class's [`class_cost`] (its property scans included) and
/// each lone searched class's ([`lone_at`], #2336), the
/// sort of the class tables and the memoization plan's
/// [`memo::plan_bound`].
pub(crate) open spec fn side_bound<U>(p: &Program<U>) -> int {
    let l = p.insts@.len() as int;
    16 * l + 4 + rep_cost(p, l) + cg_pcre2_syntax::sort::sort_bound(l) + memo::plan_bound(l, p.regs as int)
}

/// The tables a well-formed program carries beside it: the class tables,
/// the class runs, the position-register table and the memoization plan.
/// Its refusals are running out of memory and [`pos_regs`]'. `known`
/// says every class's ranges are sorted ([`classes_sorted`], a compiled
/// program's), so no class's are checked ([`sorted_counted`], #2335).
#[allow(clippy::collapsible_if)]
fn side_tables<U>(prog: Program<U>, possess: bool, known: bool, Tracked(m): Tracked<&mut Meter>) -> (r: Result<
    VerifiedProgram<U>,
    VerifyError,
>)
    requires
        wf(&prog),
        known ==> classes_sorted(prog.classes@),
    ensures
        r matches Ok(v) ==> v.program() == prog && v.tables_ok(),
        r matches Err(e) ==> e.code == codes::ERROR_INTERNAL || e == no_memory_spec(),
        r matches Err(e) ==> e == no_memory_spec() || !pos_regs_fit(&prog),
        final(m).n <= old(m).n + side_bound(&prog),
{
    let ghost l = prog.insts@.len() as int;
    proof {
        lemma_rep_mono(&prog, 0, l);
        cg_pcre2_syntax::sort::lemma_sort_bound_mono(0, l);
        memo::lemma_plan_bound(l, prog.regs as int);
    }
    let mut class_low: Vec<ClassTable> = Vec::new();
    let repeats = repeated_count(&prog, Tracked(m));
    if reserve_exact_counted(&mut class_low, repeats, Tracked(m)).is_err() {
        return Err(no_memory());
    }
    let mut seen = PropTables::new();
    // (A `for (class, c) in repeated_classes(&prog)` loop.)
    // Nested `if let`s, not a let chain, which Verus does not support.
    let mut pc: usize = 0;
    while pc < prog.insts.len()
        invariant
            seen_ok(seen@),
            known ==> classes_sorted(prog.classes@),
            tables_ok_for(&prog, class_low@),
            tables_cover(&prog, class_low@, pc as int),
            l == prog.insts@.len(),
            class_low@.len() <= pc,
            pc <= l,
            0 <= cg_pcre2_syntax::sort::sort_bound(l),
            0 <= memo::plan_bound(l, prog.regs as int),
            m.n <= old(m).n + 2 * l + 1 + 4 * pc + rep_cost(&prog, pc as int),
        decreases prog.insts@.len() - pc,
    {
        proof {
            m.n = m.n + 1;
            lemma_rep_mono(&prog, pc as int + 1, l);
            lemma_rep_mono(&prog, pc as int, pc as int + 1);
        }
        let ghost before = class_low@;
        if let Some((class, c)) = repeated_class(&prog, pc, Tracked(m)) {
            proof {
                assert(rep_at(&prog, pc as int) == Some(*c));
            }
            if let Some(low) = low_membership_counted(c, &mut seen, Tracked(m))? {
                // The room reserved above is a count of the repeated
                // classes, which the proof does not tie to this loop, so
                // each push makes sure of its own room.
                if reserve_one_counted(&mut class_low, Tracked(m)).is_err() {
                    return Err(no_memory());
                }
                proof {
                    if known {
                        lemma_classes_sorted_at(prog.classes@, class as int);
                    }
                }
                let sorted = known || sorted_counted(c.ranges.as_slice(), Tracked(m));
                crate::budget::push_within(&mut class_low, ClassTable { class, low, sorted });
            }
        } else if let Some((class, c)) = lone_class(&prog, pc, Tracked(m)) {
            // A class tested one character at a time gets a table only
            // to say its ranges are sorted, so `class_hit` searches them
            // (#2336); an unsorted one keeps the scan and needs none.
            proof {
                if known {
                    lemma_classes_sorted_at(prog.classes@, class as int);
                }
            }
            if known || sorted_counted(c.ranges.as_slice(), Tracked(m)) {
                if let Some(low) = low_membership_counted(c, &mut seen, Tracked(m))? {
                    if reserve_one_counted(&mut class_low, Tracked(m)).is_err() {
                        return Err(no_memory());
                    }
                    crate::budget::push_within(&mut class_low, ClassTable { class, low, sorted: true });
                }
            }
        }
        proof {
            assert forall|q: int, i: u32|
                q < pc + 1 && #[trigger] repeats_class(&prog, q, i) && low_defined(prog.classes@[i as int]) implies exists|k: int|
                    0 <= k < class_low@.len() && #[trigger] class_low@[k].class == i by {
                if q < pc {
                    let k = choose|k: int| 0 <= k < before.len() && #[trigger] before[k].class == i;
                    assert(class_low@[k] == before[k]);
                } else {
                    assert(class_low@[class_low@.len() - 1].class == i);
                }
            }
        }
        pc += 1;
    }
    let ghost unsorted = class_low@;
    proof {
        cg_pcre2_syntax::sort::lemma_sort_bound_mono(class_low@.len() as int, l);
    }
    sort_tables(class_low.as_mut_slice(), Tracked(m));
    proof {
        assert forall|q: int, i: u32|
            q < prog.insts@.len() && #[trigger] repeats_class(&prog, q, i) && low_defined(prog.classes@[i as int]) implies exists|k: int|
                0 <= k < class_low@.len() && #[trigger] class_low@[k].class == i by {
            let j = choose|j: int| 0 <= j < unsorted.len() && #[trigger] unsorted[j].class == i;
            assert(class_low@.contains(unsorted[j]));
            let k = choose|k: int| 0 <= k < class_low@.len() && class_low@[k] == unsorted[j];
            assert(class_low@[k].class == i);
        }
        assert forall|k: int| 0 <= k < class_low@.len() implies {
            let t = #[trigger] class_low@[k];
            &&& t.class < prog.classes@.len()
            &&& low_of(prog.classes@[t.class as int], t.low)
            &&& (t.sorted ==> ranges_sorted(prog.classes@[t.class as int].ranges@))
        } by {
            assert(unsorted.contains(class_low@[k]));
            let j = choose|j: int| 0 <= j < unsorted.len() && unsorted[j] == class_low@[k];
            assert(unsorted[j] == class_low@[k]);
        }
    }
    let mut class_runs: Vec<u32> = Vec::new();
    let runs = run_count(&prog, Tracked(m));
    if reserve_exact_counted(&mut class_runs, runs, Tracked(m)).is_err() {
        return Err(no_memory());
    }
    // Before the runs: the class tables' scans and their sort, and
    // `run_count`'s, with the calls their rounds make and two
    // reservations.
    let ghost n1 = m.n;
    proof {
        assert(n1 <= old(m).n + 8 * l + 2 + rep_cost(&prog, l) + cg_pcre2_syntax::sort::sort_bound(l));
    }
    // (A `windows(2).enumerate().filter_map(..)` over the instructions.)
    let mut pc: usize = 0;
    while pc < prog.insts.len()
        invariant
            runs_ok(&prog, class_runs@),
            forall|k: int| 0 <= k < class_runs@.len() ==> (#[trigger] class_runs@[k]) < pc,
            runs_cover(&prog, class_runs@, pc as int),
            l == prog.insts@.len(),
            m.n <= n1 + 3 * pc,
            pc <= l,
            n1 <= old(m).n + 8 * l + 2 + rep_cost(&prog, l) + cg_pcre2_syntax::sort::sort_bound(l),
            0 <= memo::plan_bound(l, prog.regs as int),
        decreases prog.insts@.len() - pc,
    {
        proof {
            m.n = m.n + 1;
        }
        let ghost before = class_runs@;
        if let Some(i) = class_run_at(&prog, pc, Tracked(m)) {
            // As for `class_low` above.
            if reserve_one_counted(&mut class_runs, Tracked(m)).is_err() {
                return Err(no_memory());
            }
            crate::budget::push_within(&mut class_runs, i);
        }
        proof {
            assert forall|q: int| 0 <= q < pc + 1 && #[trigger] class_run(&prog, q) implies exists|k: int|
                0 <= k < class_runs@.len() && class_runs@[k] == q by {
                if q < pc {
                    let k = choose|k: int| 0 <= k < before.len() && before[k] == q;
                    assert(class_runs@[k] == before[k]);
                } else {
                    assert(class_runs@[before.len() as int] == q);
                }
            }
        }
        pc += 1;
    }
    let pos_regs = pos_regs(&prog, Tracked(m))?;
    let plan = plan_of(&prog, Tracked(m));
    proof {
        assert(crate::vm::exec::runs_increasing(class_runs@)) by {
            assert forall|j: int, k: int| 0 <= j < k < class_runs@.len() implies #[trigger] class_runs@[j] < #[trigger] class_runs@[k] by {
                assert(runs_ok(&prog, class_runs@));
            }
        }
    }
    let rep_info = rep_info_of(&prog, class_runs.as_slice(), possess, Tracked(m))?;
    Ok(VerifiedProgram {
        prog,
        plan,
        class_low,
        class_runs,
        pos_regs,
        rep_info,
        possess,
        bt: super::bt::new_cell(),
    })
}


/// The position-register table `t` of `p` (OV1): a flag per register up
/// to the highest a `Capture` reads (a register past the table is not
/// flagged), set for every register a `Capture` takes its group's start
/// from, and clear for every register a `RegSet` or `RegIncr` writes. So a
/// flagged register is written only by `RegSavePos` (and by a recursion's
/// restore, which checks), and always holds a subject position.
pub open spec fn pos_regs_ok<U>(p: &Program<U>, t: Seq<bool>) -> bool {
    forall|i: int| 0 <= i < p.insts@.len() ==> match #[trigger] p.insts@[i] {
        Inst::Capture { reg, .. } => (reg as int) < t.len() && t[reg as int],
        Inst::RegSet { reg, .. } => !((reg as int) < t.len() && t[reg as int]),
        Inst::RegIncr { reg } => !((reg as int) < t.len() && t[reg as int]),
        _ => true,
    }
}

/// Beside [`pos_regs_ok`], the table flags only registers a `Capture`
/// reads, and is one past the highest of them long: with it, the table
/// is the only one for `p`.
pub open spec fn pos_regs_tight<U>(p: &Program<U>, t: Seq<bool>) -> bool {
    &&& forall|r: int| 0 <= r < t.len() && #[trigger] t[r] ==> exists|i: int| 0 <= i < p.insts@.len() && captures_into(p, i, r)
    &&& t.len() > 0 ==> t[t.len() - 1]
}

/// `pc` holds a `Capture` that reads register `r`.
pub open spec fn captures_into<U>(p: &Program<U>, pc: int, r: int) -> bool {
    p.insts@[pc] matches Inst::Capture { reg, .. } && reg as int == r
}

/// `pc` holds a count's write of register `r` (`RegSet`, `RegIncr`).
pub open spec fn counts_into<U>(p: &Program<U>, pc: int, r: int) -> bool {
    match p.insts@[pc] {
        Inst::RegSet { reg, .. } => reg as int == r,
        Inst::RegIncr { reg } => reg as int == r,
        _ => false,
    }
}

/// What [`pos_regs`] needs beyond [`wf`]: every `Capture` reads a
/// register below the instruction count, and no count writes one
/// (`SparseCaptureReg`, `CountedPosition`).
pub open spec fn pos_regs_fit<U>(p: &Program<U>) -> bool {
    &&& forall|i: int| 0 <= i < p.insts@.len() ==> (#[trigger] p.insts@[i] matches Inst::Capture { reg, .. } ==> (reg as int) < p.insts@.len())
    &&& forall|i: int, j: int|
        0 <= i < p.insts@.len() && 0 <= j < p.insts@.len() && #[trigger] captures_into(p, i, j) ==> forall|k: int|
            0 <= k < p.insts@.len() ==> !#[trigger] counts_into(p, k, j)
}

// ---- capture discipline (verus/theorems/OV1.md, "Stage 4") ----
//
// `wf` lets a `Capture` read any position register, wherever it was
// written: `[Save(3), Char, Save(2), Match]` and a `RegSavePos` inside a
// lookahead read by a `Capture` after it are both `wf`, and both can
// report a group whose start is after its end. [`captures_disciplined`]
// is what the compiler's programs keep instead. The scan's levels are the
// bottom one and one per begin open (as `open_after`'s stack), each with
// whether a lookaround opened it (the bottom one counts as one) and the
// registers a `RegSavePos` wrote in it.

/// The registers a `Capture` may read under the levels `cs`: those written
/// in the innermost lookaround's level and the atomic levels above it.
pub open spec fn visible(cs: Seq<(bool, Set<u32>)>) -> Set<u32>
    decreases cs.len(),
{
    if cs.len() == 0 {
        Set::empty()
    } else if cs.last().0 {
        cs.last().1
    } else {
        cs.last().1.union(visible(cs.drop_last()))
    }
}

/// The instruction at `pc`'s effect on the levels; `None` for a `Save`, a
/// `Capture` of a register not [`visible`], or an end with no begin open.
pub open spec fn cstep(insts: Seq<Inst>, cs: Seq<(bool, Set<u32>)>, pc: int) -> Option<
    Seq<(bool, Set<u32>)>,
> {
    match insts[pc] {
        Inst::AtomicStart => Some(cs.push((false, Set::empty()))),
        Inst::LookStart { .. } => Some(cs.push((true, Set::empty()))),
        Inst::AtomicEnd | Inst::LookEnd => if cs.len() > 1 {
            Some(cs.drop_last())
        } else {
            None
        },
        Inst::RegSavePos { reg } => if cs.len() > 0 {
            Some(cs.update(cs.len() - 1, (cs.last().0, cs.last().1.insert(reg))))
        } else {
            None
        },
        Inst::Save(_) => None,
        Inst::Capture { reg, .. } => if visible(cs).contains(reg) {
            Some(cs)
        } else {
            None
        },
        _ => Some(cs),
    }
}

/// The levels after the first `n` instructions.
pub open spec fn cscan(insts: Seq<Inst>, n: nat) -> Option<Seq<(bool, Set<u32>)>>
    decreases n,
{
    if n == 0 {
        Some(seq![(true, Set::empty())])
    } else {
        match cscan(insts, (n - 1) as nat) {
            Some(cs) => cstep(insts, cs, n - 1),
            None => None,
        }
    }
}

/// The program has no `Save`, and each `Capture { group, reg }` reads a
/// register a `RegSavePos` wrote before it with no lookaround boundary
/// between: in the level the `Capture` is in, or in one under it that
/// only atomic groups separate (`(*ACCEPT)` closes the groups open around
/// it, atomic groups included).
pub open spec fn captures_disciplined<U>(p: &Program<U>) -> bool {
    cscan(p.insts@, p.insts@.len()) is Some
}

/// The scan refuses a `Save`: `[Save(3), Save(2), Match]` sets group 1 to
/// whatever the two positions are.
proof fn lemma_cscan_refuses_save() {
    let insts = seq![Inst::Save(3), Inst::Save(2), Inst::Match];
    assert(cscan(insts, 1) is None);
    assert(cscan(insts, 2) is None);
    assert(cscan(insts, 3) is None);
}

/// The scan refuses a `Capture` of a register written inside a lookahead
/// it follows: the lookahead's level is gone, and the position the
/// register holds may be past the one the `Capture` ends the group at.
proof fn lemma_cscan_refuses_lookahead_save() {
    let look = Inst::LookStart {
        look: super::prog::Look { kind: LookKind::Ahead, negated: false, atomic: true },
        end: 2,
        cond_no: None,
    };
    let insts = seq![look, Inst::RegSavePos { reg: 0 }, Inst::LookEnd, Inst::Capture { group: 1, reg: 0 }, Inst::Match];
    let empty = Set::<u32>::empty();
    assert(cscan(insts, 0) == Some(seq![(true, empty)]));
    assert(cscan(insts, 1) == Some(seq![(true, empty), (true, empty)])) by {
        assert(seq![(true, empty)].push((true, empty)) =~= seq![(true, empty), (true, empty)]);
    }
    assert(cscan(insts, 2) == Some(seq![(true, empty), (true, empty.insert(0))])) by {
        let cs = seq![(true, empty), (true, empty)];
        assert(cs.update(1, (true, empty.insert(0))) =~= seq![(true, empty), (true, empty.insert(0))]);
    }
    assert(cscan(insts, 3) == Some(seq![(true, empty)])) by {
        assert(seq![(true, empty), (true, empty.insert(0))].drop_last() =~= seq![(true, empty)]);
    }
    assert(!visible(seq![(true, empty)]).contains(0));
    assert(cscan(insts, 4) is None);
    assert(cscan(insts, 5) is None);
}

// ---- capture frames (verus/theorems/OV1.md, "Stage 4") ----
//
// [`captures_disciplined`] is lexical: a register is visible once its
// `RegSavePos` is behind the scan, whether or not the path a run takes
// passes it. [`captures_framed`] is the path form. Each `Capture` lies in
// the frame of its group: from the group's `RegSavePos` to its closing
// `Capture`, entered only through that `RegSavePos`. So every path from
// the program's start to a `Capture` passes the group's `RegSavePos`
// after the last time it entered the frame. A `Capture` before the
// frame's end is one `(*ACCEPT)` emits for a group open at it; the one
// at the end closes the group.

/// `t` is where the instruction at `pc` goes on within its lookaround
/// body and its call: a `LookStart` into its body, past the lookaround or
/// to its "no" branch; a `Recurse` to the instruction after it, where the
/// call returns; a `RepeatOne` past its item. `Match`, `Fail`, `LookEnd`
/// and `(*ACCEPT)` go on nowhere in it: they end the match, the
/// lookaround or the call.
pub open spec fn next_pc(insts: Seq<Inst>, pc: int, t: int) -> bool {
    inst_next(insts[pc], pc, t)
}

/// [`next_pc`] of instruction `i` at `pc`.
pub open spec fn inst_next(i: Inst, pc: int, t: int) -> bool {
    match i {
        Inst::Split { first, second } => t == first || t == second,
        Inst::Jump(x) => t == x,
        Inst::Repeat { exit, .. } => t == pc + 1 || t == exit,
        Inst::NullCheck { exit, .. } => t == pc + 1 || t == exit,
        Inst::Cond { no, .. } => t == pc + 1 || t == no,
        Inst::RepeatOne { .. } => t == pc + 2,
        Inst::LookStart { end, cond_no, .. } => t == pc + 1 || t == end + 1 || (cond_no matches Some(no) && t
            == no),
        Inst::Match | Inst::Fail | Inst::LookEnd => false,
        Inst::Verb { verb, .. } => !(verb is Accept) && t == pc + 1,
        _ => t == pc + 1,
    }
}

/// Control comes into the code after `s`, up to `c`, only from `s` to
/// `c - 1`.
pub open spec fn entered_at(insts: Seq<Inst>, s: int, c: int) -> bool {
    forall|pc: int, t: int|
        0 <= pc < insts.len() && #[trigger] next_pc(insts, pc, t) && s < t <= c ==> s <= pc < c
}

/// `a` is the start of `b`.
pub(crate) open spec fn seq_prefix<A>(a: Seq<A>, b: Seq<A>) -> bool {
    a.len() <= b.len() && b.take(a.len() as int) == a
}

/// The code from `s` to `c` nests with the begins (lookaround bodies and
/// atomic groups), in the scan `balanced` reads: the begins open at each
/// instruction from `s` to `c` keep those open at `s` beneath them, and
/// the ones open after `c` are those open at `s`. So a lookaround that
/// starts in the code ends in it, and one open at `s` is still open after
/// `c`.
pub closed spec fn nested(insts: Seq<Inst>, s: int, c: int) -> bool {
    &&& 0 <= s
    &&& open_after(insts, s as nat) is Some
    &&& forall|k: int|
        s <= k <= c + 1 ==> #[trigger] open_after(insts, k as nat) is Some && seq_prefix(
            open_after(insts, s as nat)->Some_0,
            open_after(insts, k as nat)->Some_0,
        )
    &&& open_after(insts, (c + 1) as nat) == open_after(insts, s as nat)
}

/// [`nested`] from the scan (for the compiler, which builds the scan
/// without seeing `nested`'s definition).
pub(crate) proof fn lemma_nested_intro(insts: Seq<Inst>, s: int, c: int)
    requires
        0 <= s,
        open_after(insts, s as nat) is Some,
        forall|k: int|
            s <= k <= c + 1 ==> #[trigger] open_after(insts, k as nat) is Some && seq_prefix(
                open_after(insts, s as nat)->Some_0,
                open_after(insts, k as nat)->Some_0,
            ),
        open_after(insts, (c + 1) as nat) == open_after(insts, s as nat),
    ensures
        nested(insts, s, c),
{
}

/// A capture group's frame: its `RegSavePos { reg }` at `s` and its
/// closing `Capture { reg, .. }` at `c`, with the code between entered only
/// at `s` and nested with the lookaround bodies and atomic groups.
pub open spec fn frame(insts: Seq<Inst>, s: int, c: int) -> bool {
    &&& 0 <= s < c < insts.len()
    &&& match (insts[s], insts[c]) {
        (Inst::RegSavePos { reg }, Inst::Capture { reg: r, .. }) => r == reg,
        _ => false,
    }
    &&& entered_at(insts, s, c)
    &&& nested(insts, s, c)
}

/// Every `Capture` lies in a frame that a `Capture` of the same group and
/// register closes: after its `RegSavePos`, and at its end or before it
/// (a `Capture` of `(*ACCEPT)`).
pub open spec fn captures_framed<U>(p: &Program<U>) -> bool {
    forall|q: int|
        0 <= q < p.insts@.len() && (#[trigger] p.insts@[q]) is Capture ==> exists|s: int, c: int|
            #![trigger frame(p.insts@, s, c)]
            frame(p.insts@, s, c) && s < q <= c && p.insts@[c] == p.insts@[q]
}

/// Each `Recurse` calls the whole pattern at 0, or its capture group at
/// the start of one of the group's frames, whose `RegSavePos` sets the
/// group's register as the call enters.
pub open spec fn calls_framed<U>(p: &Program<U>) -> bool {
    forall|pc: int|
        0 <= pc < p.insts@.len() && (#[trigger] p.insts@[pc]) is Recurse ==> match p.insts@[pc] {
            Inst::Recurse { group, target, .. } => if group == 0 {
                target == 0
            } else {
                exists|c: int|
                    #![trigger frame(p.insts@, target as int, c)]
                    frame(p.insts@, target as int, c) && (p.insts@[c] matches Inst::Capture { group: g, .. } && g == group)
            },
            _ => true,
        }
}

/// A call into a group anywhere but its `RegSavePos` has no frame to start:
/// in `[Recurse(1, 2), RegSavePos(0), Char, Capture(1, 0), Match]` the call
/// enters past the `RegSavePos`.
proof fn lemma_calls_refuse_past_start() {
    let insts = seq![
        Inst::Recurse { group: 1, target: 2, returns: None },
        Inst::RegSavePos { reg: 0 },
        Inst::Char(97),
        Inst::Capture { group: 1, reg: 0 },
        Inst::Match,
    ];
    assert forall|c: int| !frame(insts, 2, c) by {
        assert(insts[2] == Inst::Char(97));
    }
}

/// The frames refuse a jump into a group past its `RegSavePos`, which the
/// scan lets through: in `[Split(1, 3), RegSavePos(0), Char, Capture(1, 0),
/// Match]` the `Split`'s second branch reaches the `Capture` with register 0
/// unwritten, or written by an earlier pass.
proof fn lemma_frames_refuse_jump_in() {
    let insts = seq![
        Inst::Split { first: 1, second: 3 },
        Inst::RegSavePos { reg: 0 },
        Inst::Char(97),
        Inst::Capture { group: 1, reg: 0 },
        Inst::Match,
    ];
    let empty = Set::<u32>::empty();
    // The scan accepts it.
    assert(cscan(insts, 0) == Some(seq![(true, empty)]));
    assert(cscan(insts, 1) == Some(seq![(true, empty)]));
    assert(cscan(insts, 2) == Some(seq![(true, empty.insert(0))])) by {
        assert(seq![(true, empty)].update(0, (true, empty.insert(0))) =~= seq![(true, empty.insert(0))]);
    }
    let one = seq![(true, empty.insert(0))];
    assert(visible(one).contains(0));
    assert(cscan(insts, 3) == Some(one));
    assert(cscan(insts, 4) == Some(one));
    assert(cscan(insts, 5) == Some(one));
    // No frame holds its `Capture`: the only one would be 1 to 3, and the
    // `Split` at 0 goes to 3.
    assert forall|s: int, c: int| frame(insts, s, c) && s < 3 <= c implies insts[c] != insts[3] by {
        if insts[c] == insts[3] {
            assert(c == 3);
            assert(s == 1);
            assert(next_pc(insts, 0, 3));
        }
    }
}

/// The frames refuse a group that an atomic group straddles, which the
/// scan and the entry let through: in `[RegSavePos(0), AtomicStart,
/// Capture(1, 0), AtomicEnd, Match]` the group's code is entered only at
/// its start, but the atomic group it opens is still open after its
/// `Capture`.
proof fn lemma_frames_refuse_straddle() {
    let insts = seq![
        Inst::RegSavePos { reg: 0 },
        Inst::AtomicStart,
        Inst::Capture { group: 1, reg: 0 },
        Inst::AtomicEnd,
        Inst::Match,
    ];
    let empty = Set::<u32>::empty();
    // The scan accepts it: the `Capture` sees through the atomic level.
    assert(cscan(insts, 0) == Some(seq![(true, empty)]));
    assert(cscan(insts, 1) == Some(seq![(true, empty.insert(0))])) by {
        assert(seq![(true, empty)].update(0, (true, empty.insert(0))) =~= seq![(true, empty.insert(0))]);
    }
    let two = seq![(true, empty.insert(0)), (false, empty)];
    assert(cscan(insts, 2) == Some(two)) by {
        assert(seq![(true, empty.insert(0))].push((false, empty)) =~= two);
    }
    assert(two.drop_last() =~= seq![(true, empty.insert(0))]);
    assert(two.last() == (false, empty));
    assert(visible(seq![(true, empty.insert(0))]).contains(0));
    assert(visible(two) == empty.union(visible(two.drop_last())));
    assert(visible(two).contains(0));
    assert(cscan(insts, 3) == Some(two));
    assert(cscan(insts, 4) == Some(seq![(true, empty.insert(0))]));
    assert(cscan(insts, 5) is Some);
    // It is entered only at its start.
    assert(entered_at(insts, 0, 2));
    // But it does not nest: the atomic group is open after the `Capture`.
    assert(open_after(insts, 0) == Some(Seq::<Open>::empty()));
    assert(open_after(insts, 1) == Some(Seq::<Open>::empty()));
    assert(open_after(insts, 2) == Some(seq![Open::Atomic])) by {
        assert(Seq::<Open>::empty().push(Open::Atomic) =~= seq![Open::Atomic]);
    }
    assert(open_after(insts, 3) == Some(seq![Open::Atomic]));
    assert(seq![Open::Atomic] != Seq::<Open>::empty()) by {
        assert(seq![Open::Atomic].len() == 1);
    }
    assert(!nested(insts, 0, 2));
    assert(!frame(insts, 0, 2));
}

/// The table [`pos_regs_ok`] states, or `PCRE2_ERROR_INTERNAL` for a program
/// in which a `Capture`'s register is also a count's (`CountedPosition`) or
/// is not below the instruction count (`SparseCaptureReg`). Its size is one
/// past the highest register a `Capture` reads, so at most the instruction
/// count, whatever the program's register count.
fn pos_regs<U>(prog: &Program<U>, Tracked(m): Tracked<&mut Meter>) -> (r: Result<Vec<bool>, VerifyError>)
    requires
        wf(prog),
    ensures
        r matches Ok(t) ==> pos_regs_ok(prog, t@) && t@.len() <= prog.insts@.len(),
        r matches Ok(t) ==> pos_regs_tight(prog, t@),
        r matches Err(e) ==> e.code == codes::ERROR_INTERNAL || e == no_memory_spec(),
        r matches Err(e) ==> e == no_memory_spec() || !pos_regs_fit(prog),
        final(m).n <= old(m).n + 4 * prog.insts@.len() + 1,
{
    let ghost l = prog.insts@.len() as int;
    // One past the highest register a `Capture` reads.
    let mut n: usize = 0;
    let mut pc: usize = 0;
    while pc < prog.insts.len()
        invariant
            m.n == old(m).n + pc,
            pc <= prog.insts@.len(),
            n <= prog.insts@.len(),
            pc <= prog.insts@.len(),
            forall|i: int| 0 <= i < pc ==> (#[trigger] prog.insts@[i] matches Inst::Capture { reg, .. } ==> (reg as int) < n),
            n > 0 ==> exists|i: int| 0 <= i < pc && #[trigger] captures_into(prog, i, n - 1),
        decreases prog.insts@.len() - pc,
    {
        proof {
            m.n = m.n + 1;
        }
        if let Inst::Capture { reg, .. } = prog.insts[pc] {
            let reg = reg as usize;
            if reg >= prog.insts.len() {
                proof {
                    assert(prog.insts@[pc as int] matches Inst::Capture { .. });
                }
                return Err(VerifyError { code: codes::ERROR_INTERNAL, pc, reason: VerifyReason::SparseCaptureReg });
            }
            if reg >= n {
                n = reg + 1;
                proof {
                    assert(captures_into(prog, pc as int, n - 1));
                }
            }
        }
        pc += 1;
    }
    let mut t: Vec<bool> = Vec::new();
    if reserve_exact_counted(&mut t, n, Tracked(m)).is_err() {
        return Err(no_memory());
    }
    // (A `vec![false; n]`.)
    while t.len() < n
        invariant
            t@.len() <= n,
            n > 0 ==> exists|i: int| 0 <= i < prog.insts@.len() && #[trigger] captures_into(prog, i, n - 1),
            forall|r: int| 0 <= r < t@.len() ==> !t@[r],
            crate::budget::spec_capacity(&t) >= n,
            n <= l,
            l == prog.insts@.len(),
            m.n == old(m).n + l + 1 + t@.len(),
        decreases n - t@.len(),
    {
        proof {
            m.n = m.n + 1;
        }
        crate::budget::push_within(&mut t, false);
    }
    // The registers a `Capture` reads.
    let mut pc: usize = 0;
    while pc < prog.insts.len()
        invariant
            m.n <= old(m).n + 2 * l + 1 + pc,
            l == prog.insts@.len(),
            pc <= l,
            t@.len() == n,
            forall|i: int| 0 <= i < prog.insts@.len() ==> (#[trigger] prog.insts@[i] matches Inst::Capture { reg, .. } ==> (reg as int) < n),
            forall|i: int| 0 <= i < pc ==> (#[trigger] prog.insts@[i] matches Inst::Capture { reg, .. } ==> t@[reg as int]),
            pc <= prog.insts@.len(),
            forall|r: int| 0 <= r < t@.len() && #[trigger] t@[r] ==> exists|i: int| 0 <= i < pc && captures_into(prog, i, r),
            n > 0 ==> exists|i: int| 0 <= i < prog.insts@.len() && #[trigger] captures_into(prog, i, n - 1),
        decreases prog.insts@.len() - pc,
    {
        proof {
            m.n = m.n + 1;
        }
        let ghost t0 = t@;
        match prog.insts[pc] {
            Inst::Capture { reg, .. } if (reg as usize) < t.len() => t.set(reg as usize, true),
            _ => {},
        }
        proof {
            assert forall|r: int| 0 <= r < t@.len() && #[trigger] t@[r] implies exists|i: int| 0 <= i < pc + 1 && captures_into(prog, i, r) by {
                if t0[r] {
                    let i = choose|i: int| 0 <= i < pc && captures_into(prog, i, r);
                    assert(captures_into(prog, i, r));
                } else {
                    assert(captures_into(prog, pc as int, r));
                }
            }
        }
        pc += 1;
    }
    proof {
        if n > 0 {
            let i = choose|i: int| 0 <= i < prog.insts@.len() && #[trigger] captures_into(prog, i, n - 1);
            assert(prog.insts@[i] matches Inst::Capture { .. });
        }
    }
    // No count register among them.
    let mut pc: usize = 0;
    while pc < prog.insts.len()
        invariant
            m.n <= old(m).n + 3 * l + 1 + pc,
            l == prog.insts@.len(),
            pc <= l,
            t@.len() == n,
            forall|i: int| 0 <= i < prog.insts@.len() ==> (#[trigger] prog.insts@[i] matches Inst::Capture { reg, .. } ==> (reg as int) < t@.len() && t@[reg as int]),
            forall|r: int| 0 <= r < t@.len() && #[trigger] t@[r] ==> exists|i: int| 0 <= i < prog.insts@.len() && captures_into(prog, i, r),
            n > 0 ==> t@[n - 1],
            forall|i: int| 0 <= i < pc ==> match #[trigger] prog.insts@[i] {
                Inst::RegSet { reg, .. } => !((reg as int) < t@.len() && t@[reg as int]),
                Inst::RegIncr { reg } => !((reg as int) < t@.len() && t@[reg as int]),
                _ => true,
            },
        decreases prog.insts@.len() - pc,
    {
        proof {
            m.n = m.n + 1;
        }
        let counted = match prog.insts[pc] {
            Inst::RegSet { reg, .. } => matches!(t.get(reg as usize), Some(true)),
            Inst::RegIncr { reg } => matches!(t.get(reg as usize), Some(true)),
            _ => false,
        };
        if counted {
            proof {
                let r = match prog.insts@[pc as int] {
                    Inst::RegSet { reg, .. } => reg as int,
                    Inst::RegIncr { reg } => reg as int,
                    _ => 0,
                };
                assert(counts_into(prog, pc as int, r));
                assert(t@[r]);
                let i = choose|i: int| 0 <= i < prog.insts@.len() && captures_into(prog, i, r);
                assert(captures_into(prog, i, r));
            }
            return Err(VerifyError { code: codes::ERROR_INTERNAL, pc, reason: VerifyReason::CountedPosition });
        }
        pc += 1;
    }
    Ok(t)
}


fn check<U>(prog: &Program<U>) -> (r: Result<(), VerifyError>)
    ensures
        r is Ok ==> wf(prog),
        r matches Err(e) ==> e == no_memory_spec() || !wf(prog),
        r matches Err(e) ==> e.code == codes::ERROR_INTERNAL || e == no_memory_spec(),
{
    let mut c = Checker { prog, pc: 0 };
    if prog.insts.is_empty() {
        return c.fail(VerifyReason::Empty);
    }
    if prog.captures > MAX_CAPTURES {
        return c.fail(VerifyReason::TooManyCaptures);
    }
    let mut k: usize = 0;
    while k < prog.classes.len()
        invariant
            k <= prog.classes@.len(),
            forall|k2: int, j: int|
                0 <= k2 < k && 0 <= j < prog.classes@[k2].ranges@.len() ==> {
                    let r = #[trigger] prog.classes@[k2].ranges@[j];
                    r.0 <= r.1
                },
        decreases prog.classes@.len() - k,
    {
        let class = &prog.classes[k];
        let mut j: usize = 0;
        while j < class.ranges.len()
            invariant
                class == &prog.classes@[k as int],
                k < prog.classes@.len(),
                j <= class.ranges@.len(),
                forall|j2: int| 0 <= j2 < j ==> {
                    let r = #[trigger] class.ranges@[j2];
                    r.0 <= r.1
                },
            decreases class.ranges@.len() - j,
        {
            let (lo, hi) = class.ranges[j];
            if lo > hi {
                proof {
                    assert(prog.classes@[k as int].ranges@[j as int] == (lo, hi));
                }
                return c.fail(VerifyReason::BadOperand);
            }
            j += 1;
        }
        k += 1;
    }
    let mut k: usize = 0;
    while k < prog.lists.len()
        invariant
            k <= prog.lists@.len(),
            forall|k2: int| 0 <= k2 < k ==> (#[trigger] prog.lists@[k2])@.len() > 0,
        decreases prog.lists@.len() - k,
    {
        if prog.lists[k].is_empty() {
            proof {
                assert(prog.lists@[k as int]@.len() == 0);
            }
            return c.fail(VerifyReason::BadOperand);
        }
        k += 1;
    }
    let mut k: usize = 0;
    while k < prog.names.len()
        invariant
            c.prog == prog,
            k <= prog.names@.len(),
            forall|k2: int| 0 <= k2 < k ==> 1 <= (#[trigger] prog.names@[k2]).group <= prog.captures,
        decreases prog.names@.len() - k,
    {
        let name = &prog.names[k];
        proof {
            if wf(prog) {
                assert(1 <= prog.names@[k as int].group <= prog.captures);
            }
        }
        if name.group == 0 {
            return c.fail(VerifyReason::GroupOutOfRange);
        }
        c.group(name.group)?;
        k += 1;
    }
    let slots = prog.slot_count();
    let len = prog.insts.len();
    let mut open: Vec<Open> = Vec::new();
    let mut pc: usize = 0;
    while pc < len
        invariant
            c.prog == prog,
            len == prog.insts@.len(),
            len > 0,
            prog.captures <= MAX_CAPTURES,
            slots == spec_slot_count(prog.captures),
            tables_ok(prog),
            pc <= len,
            forall|q: int| 0 <= q < pc ==> inst_ok(prog, q),
            forall|q: int|
                0 <= q < pc && can_fall_through(#[trigger] prog.insts@[q]) ==> q + 1 < len,
            open_after(prog.insts@, pc as nat) == Some(open@),
        decreases len - pc,
    {
        let inst = &prog.insts[pc];
        c.pc = pc;
        let ghost open0 = open@;
        proof {
            if wf(prog) {
                assert(inst_ok(prog, pc as int));
                lemma_open_some(prog.insts@, (pc + 1) as nat);
                assert(open_after(prog.insts@, (pc + 1) as nat) == step_open(open0, prog.insts@[pc as int], pc as int));
            }
        }
        let falls_through = match *inst {
            Inst::Char(_)
            | Inst::CharCaseless(..)
            | Inst::NotChar(_)
            | Inst::NotCharCaseless(..)
            | Inst::Any
            | Inst::AnyUnit
            | Inst::AnyNotNewline
            | Inst::Prop { .. }
            | Inst::ExtGrapheme
            | Inst::AnyNewline
            | Inst::HSpace { .. }
            | Inst::VSpace { .. }
            | Inst::UcpWordBoundary { .. }
            | Inst::Assert(_)
            | Inst::WordBoundary { .. }
            | Inst::SetStart => true,
            Inst::Literal(i) => {
                c.index(i, prog.literals.len())?;
                let lit = usize::try_from(i).ok().and_then(|i: usize| -> (r: Option<&Vec<U>>)
                    ensures
                        r == (if i < prog.literals@.len() {
                            Some(&prog.literals@[i as int])
                        } else {
                            None::<&Vec<U>>
                        }),
                    { prog.literals.get(i) });
                let empty = match lit {
                    Some(l) => l.is_empty(),
                    None => true,
                };
                if empty {
                    return c.fail(VerifyReason::BadOperand);
                }
                true
            }
            Inst::Class(i) => {
                c.index(i, prog.classes.len())?;
                true
            }
            Inst::LiteralAlt { .. } | Inst::BackrefWide { .. } | Inst::AnyWide { .. } | Inst::PropWide { .. } => {
                return c.fail(VerifyReason::BadOperand)
            },
            Inst::NlWide => return c.fail(VerifyReason::BadOperand),
            Inst::CaselessSet(i) => {
                c.index(i, prog.sets.len())?;
                true
            }
            Inst::Split { first, second } => {
                c.target(first)?;
                c.target(second)?;
                false
            }
            Inst::Jump(t) => {
                c.target(t)?;
                false
            }
            Inst::RegSet { reg, .. }
            | Inst::RegIncr { reg }
            | Inst::RegSavePos { reg }
            | Inst::ScriptRun { reg } => {
                c.reg(reg)?;
                true
            }
            Inst::Repeat {
                reg,
                min,
                max,
                exit,
                ..
            } => {
                c.reg(reg)?;
                c.target(exit)?;
                if min > max {
                    return c.fail(VerifyReason::BadOperand);
                }
                true
            }
            Inst::NullCheck { reg, exit } => {
                c.reg(reg)?;
                c.target(exit)?;
                true
            }
            Inst::Save(slot) => {
                match usize::try_from(slot) {
                    Ok(s) if s < slots => {}
                    _ => return c.fail(VerifyReason::SlotOutOfRange),
                }
                true
            }
            Inst::Capture { group, reg } => {
                if group == 0 {
                    return c.fail(VerifyReason::GroupOutOfRange);
                }
                c.group(group)?;
                c.reg(reg)?;
                true
            }
            Inst::Match | Inst::Fail => false,
            Inst::RepeatOne { min, max, .. } => {
                if min > max {
                    return c.fail(VerifyReason::BadOperand);
                }
                // The item is the next instruction; it falls through to
                // where the repeat goes on, which its own check covers.
                let item = pc.checked_add(1).and_then(|i: usize| -> (r: Option<&Inst>)
                    ensures
                        r == (if i < prog.insts@.len() {
                            Some(&prog.insts@[i as int])
                        } else {
                            None::<&Inst>
                        }),
                    { prog.insts.get(i) });
                match item {
                    Some(i) if i.is_repeatable_possessive() => {}
                    Some(_) => return c.fail(VerifyReason::BadOperand),
                    None => return c.fail(VerifyReason::FallsOffEnd),
                }
                true
            }
            Inst::Backref { group, .. } | Inst::BackrefCaseless { group, .. } => {
                c.group(group)?;
                true
            }
            Inst::BackrefList { list, .. } | Inst::BackrefListCaseless { list, .. } => {
                c.list(list)?;
                true
            }
            Inst::AtomicStart => {
                if crate::budget::reserve_one(&mut open).is_err() {
                    return Err(no_memory());
                }
                crate::budget::push_within(&mut open, Open::Atomic);
                true
            }
            Inst::AtomicEnd => {
                match open.pop() {
                    Some(Open::Atomic) => {}
                    _ => return c.fail(VerifyReason::Unbalanced),
                }
                true
            }
            Inst::LookStart { look, end, cond_no } => {
                c.target(end)?;
                if let Some(no) = cond_no {
                    c.target(no)?;
                }
                match look.kind {
                    LookKind::Ahead => {}
                    LookKind::Behind { min, max } => {
                        if min > max {
                            return c.fail(VerifyReason::BadOperand);
                        }
                    }
                    LookKind::ScanSubstring { list } => c.list(list)?,
                }
                let end = usize::try_from(end).unwrap_or(usize::MAX);
                if end <= pc {
                    return c.fail(VerifyReason::Unbalanced);
                }
                if crate::budget::reserve_one(&mut open).is_err() {
                    return Err(no_memory());
                }
                crate::budget::push_within(&mut open, Open::Look { end });
                true
            }
            Inst::LookEnd => {
                match open.pop() {
                    Some(Open::Look { end }) if end == pc => {}
                    _ => return c.fail(VerifyReason::Unbalanced),
                }
                true
            }
            Inst::Recurse {
                group,
                target,
                returns,
            } => {
                c.group(group)?;
                c.target(target)?;
                if let Some(list) = returns {
                    c.list(list)?;
                }
                true
            }
            Inst::GroupEnd { group } => {
                c.group(group)?;
                true
            }
            Inst::Cond { cond, no } => {
                c.target(no)?;
                match cond {
                    Condition::Group(g) | Condition::RecursionGroup(g) => c.group(g)?,
                    Condition::GroupList(l) | Condition::RecursionList(l) => c.list(l)?,
                    Condition::Recursion => {}
                }
                true
            }
            Inst::Verb { name, .. } => {
                if let Some(n) = name {
                    c.index(n, prog.verb_names.len())?;
                }
                true
            }
            Inst::Callout(i) => {
                c.index(i, prog.callouts.len())?;
                true
            }
        };
        if falls_through && pc + 1 >= len {
            proof {
                assert(falls_through == can_fall_through(prog.insts@[pc as int]));
            }
            return c.fail(VerifyReason::FallsOffEnd);
        }
        proof {
            assert(falls_through == can_fall_through(prog.insts@[pc as int]));
            assert(inst_ok(prog, pc as int));
        }
        pc += 1;
    }
    if !open.is_empty() {
        c.pc = len - 1;
        proof {
            if wf(prog) {
                assert(open_after(prog.insts@, len as nat) == Some(Seq::<Open>::empty()));
            }
        }
        return c.fail(VerifyReason::Unbalanced);
    }
    proof {
        assert(open@ =~= Seq::<Open>::empty());
        assert(wf_ranges(prog));
    }
    Ok(())
}

} // verus!

#[cfg(test)]
std::thread_local! {
    /// How many class ranges this thread's VM read testing a character
    /// above the bitmap: each range `Machine::class_has`'s scan compares,
    /// each one [`ranges_search`] probes (#2071).
    static RANGE_READS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts `n` class ranges read ([`RANGE_READS`]). Test builds only: the
/// calls are `#[cfg(test)]`, so Verus and the release build see none.
#[cfg(test)]
pub(crate) fn note_range_reads(n: usize) {
    RANGE_READS.with(|r| r.set(r.get() + n));
}

/// The class ranges this thread's VM read since the last call, and
/// zeroes the count.
#[cfg(test)]
pub(crate) fn take_range_reads() -> usize {
    RANGE_READS.with(|r| r.replace(0))
}

/// The bytes one class table takes.
pub const CLASS_TABLE_SIZE: usize = size_of::<ClassTable>();

/// The bytes one class repeat's index takes
/// ([`VerifiedProgram::class_runs`]); `side_size` uses `size_of::<u32>()`,
/// which this must equal.
pub const CLASS_RUN_SIZE: usize = size_of::<u32>();

// Outside `verus!`: a clone is a copy of a `VerifiedProgram`, so it
// keeps `VerifiedProgram::inv`, which Verus cannot see through `Program`'s
// derived `Clone`.
impl<U: Clone> Clone for VerifiedProgram<U> {
    fn clone(&self) -> Self {
        VerifiedProgram {
            prog: self.prog.clone(),
            plan: self.plan.clone(),
            class_low: self.class_low.clone(),
            class_runs: self.class_runs.clone(),
            pos_regs: self.pos_regs.clone(),
            rep_info: self.rep_info.clone(),
            possess: self.possess,
            bt: super::bt::BtCell::default(),
        }
    }
}

verus! {

/// A `RepeatOne`'s item as [`VerifiedProgram::rep_info`] holds it,
/// decoded once per program (#1879): only the items `repeat_one` and
/// `greedy_back` take on their fast path, outside UTF mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RepDec {
    /// Not decoded here: the general path.
    Other,
    /// `CharCaseless(a, b)`.
    Either(u32, u32),
    /// A class with only a bitmap (the class index).
    Bits(u32),
}

/// What `repeat_one` and `greedy_back` decode for the `RepeatOne` at an
/// instruction index, decoded once per program ([`rep_info_ok`], #1879).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct RepInfo {
    /// The item ([`dec_item`]); `Other` for every other instruction.
    pub(crate) dec: RepDec,
    /// The repeat is greedy.
    pub(crate) greedy: bool,
    /// `Machine::class_rep` of the item in the 8-bit library
    /// ([`class_rep_w`]).
    pub(crate) rep8: bool,
    /// `Machine::class_rep` of the item in the 16- and 32-bit libraries.
    pub(crate) repw: bool,
    /// The repeat's index in the class runs (`run_slot`), `u32::MAX` for
    /// none.
    pub(crate) run_slot: u32,
    /// Upstream's auto-possessification makes this greedy repeat
    /// possessive where cg-pcre2's declines (ABI-029, [`declined_at`]): a
    /// run of give-backs whose follower fails at once costs one match
    /// call, as before #2240, since upstream gives none back. Set on any
    /// entry, decoded or not; only `greedy_back`'s charge reads it, and no
    /// proof does.
    pub(crate) declined: bool,
}

/// The item a decoded [`RepDec`] stands for.
pub(crate) open spec fn dec_item(d: RepDec) -> Inst {
    match d {
        RepDec::Either(a, b) => Inst::CharCaseless(a, b),
        RepDec::Bits(i) => Inst::Class(i),
        RepDec::Other => Inst::AnyUnit,
    }
}

/// `Machine::class_rep` of `item` outside UTF mode, `w8` for the 8-bit
/// library: a class whose `class_op` is set, but for a class of every
/// code unit (of the 8-bit library) or `[^]` (`spec::any_unit_spec`).
pub(crate) open spec fn class_rep_w<U>(p: &Program<U>, item: Inst, w8: bool) -> bool {
    item matches Inst::Class(i) && i < p.classes@.len() && {
        let c = p.classes@[i as int];
        c.class_op && !(c.ranges@.len() == 0 && c.props@.len() == 0 && ((!c.negated && crate::vm::spec::bytes_all(c.bits, 0xff) && w8)
            || (c.negated && crate::vm::spec::bytes_all(c.bits, 0))))
    }
}

/// The decoded entry `e` for instruction `pc` is what decoding the
/// program there gives: a non-UTF `RepeatOne` of the item, with its mode,
/// a class item with only a bitmap, `class_rep` for either width, and
/// the repeat's index in the class runs `runs`, or none when `runs` does
/// not list it.
pub(crate) open spec fn rep_entry_ok<U>(p: &Program<U>, runs: Seq<u32>, pc: int, e: RepInfo) -> bool {
    &&& !p.utf
    &&& 0 <= pc && pc + 1 < p.insts@.len()
    &&& p.insts@[pc] matches Inst::RepeatOne { mode, .. } && e.greedy == (mode == super::prog::RepeatMode::Greedy)
    &&& p.insts@[pc + 1] == dec_item(e.dec)
    &&& (e.dec matches RepDec::Bits(i) ==> i < p.classes@.len() && p.classes@[i as int].ranges@.len() == 0
        && p.classes@[i as int].props@.len() == 0)
    &&& e.rep8 == class_rep_w(p, dec_item(e.dec), true)
    &&& e.repw == class_rep_w(p, dec_item(e.dec), false)
    &&& (e.run_slot != u32::MAX ==> e.run_slot < runs.len() && runs[e.run_slot as int] == pc)
    &&& (e.run_slot == u32::MAX ==> forall|k: int| 0 <= k < runs.len() ==> #[trigger] runs[k] != pc)
}

/// Every decoded entry of `infos` is its instruction's ([`rep_entry_ok`],
/// #1879). Opaque, so that the machine's window carries it as one term.
#[verifier::opaque]
pub(crate) open spec fn rep_info_ok<U>(p: &Program<U>, runs: Seq<u32>, infos: Seq<RepInfo>) -> bool {
    forall|pc: int| 0 <= pc < infos.len() && !((#[trigger] infos[pc]).dec is Other) ==> rep_entry_ok(p, runs, pc, infos[pc])
}

/// No entries hold [`rep_info_ok`].
pub(crate) proof fn lemma_rep_info_empty<U>(p: &Program<U>, runs: Seq<u32>)
    ensures
        rep_info_ok(p, runs, Seq::<RepInfo>::empty()),
{
    reveal(rep_info_ok);
}

/// The entry for instruction `pc` ([`rep_entry_ok`]), given its index
/// `slot` in the class runs, if they list it. No loop.
fn rep_entry_at<U>(prog: &Program<U>, pc: usize, slot: Option<usize>, Ghost(runs): Ghost<Seq<u32>>) -> (e: RepInfo)
    requires
        pc < prog.insts@.len(),
        slot matches Some(s) ==> s < runs.len() && runs[s as int] == pc,
        slot is None ==> forall|k: int| 0 <= k < runs.len() ==> #[trigger] runs[k] != pc,
    ensures
        !(e.dec is Other) ==> rep_entry_ok(prog, runs, pc as int, e),
{
    let other = RepInfo { dec: RepDec::Other, greedy: false, rep8: false, repw: false, run_slot: u32::MAX, declined: false };
    if prog.utf || prog.insts.len() - pc < 2 {
        return other;
    }
    let run_slot = match slot {
        Some(s) => match u32::try_from(s) {
            Ok(v) if v < u32::MAX => v,
            _ => return other,
        },
        None => u32::MAX,
    };
    let greedy = match prog.insts[pc] {
        Inst::RepeatOne { mode, .. } => matches!(mode, super::prog::RepeatMode::Greedy),
        _ => return other,
    };
    match prog.insts[pc + 1] {
        Inst::CharCaseless(a, b) => RepInfo { dec: RepDec::Either(a, b), greedy, rep8: false, repw: false, run_slot, declined: false },
        Inst::Class(i) => {
            if i as usize >= prog.classes.len() {
                return other;
            }
            let c = &prog.classes[i as usize];
            if !(c.ranges.is_empty() && c.props.is_empty()) {
                return other;
            }
            let full = super::exec::all_bytes(&c.bits, 0xff);
            let empty = super::exec::all_bytes(&c.bits, 0);
            // `Machine::any_unit_item`: `[^]`, and in the 8-bit library a
            // class of every code unit.
            let any_w = c.negated && empty;
            let any8 = any_w || (!c.negated && full);
            RepInfo { dec: RepDec::Bits(i), greedy, rep8: c.class_op && !any8, repw: c.class_op && !any_w, run_slot, declined: false }
        },
        _ => other,
    }
}

/// `\h`'s characters below 256 (tab, space, NBSP), as a class's bitmap.
const HSPACE_BITS: [u8; 32] = [
    0, 0x02, 0, 0, 0x01, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x01, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
];

/// `\v`'s characters below 256 (LF, VT, FF, CR, NEL), as a class's bitmap.
const VSPACE_BITS: [u8; 32] = [
    0, 0x3c, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
];

/// The row or column of upstream's `autoposstab`
/// ([`crate::analysis::possess::AUTOPOSSTAB`]) of the character type
/// upstream compiles `inst` to, where it surely is one: `.`, `\R`, `\h`,
/// `\v` and their negations, `\Z`, `\z`, `$`, and a class the compiler
/// marked as upstream's type (not `class_op`) whose bitmap is `\d`, `\s`
/// or `\w` of the program's tables, tested in place in the minimum
/// (`OP_DIGIT` and friends, so not under UCP). `None` for anything else,
/// which keeps [`declined_at`] false.
fn upstream_type<U>(prog: &Program<U>, inst: Inst) -> (r: Option<usize>)
    ensures
        r matches Some(t) ==> t < 21,
{
    match inst {
        Inst::AnyNotNewline => Some(6),
        Inst::Any => Some(7),
        Inst::AnyNewline => Some(11),
        Inst::HSpace { negated } => Some(if negated { 12 } else { 13 }),
        Inst::VSpace { negated } => Some(if negated { 14 } else { 15 }),
        Inst::Assert(super::prog::Anchor::SubjectEndOrNewline) => Some(17),
        Inst::Assert(super::prog::Anchor::SubjectEnd) => Some(18),
        Inst::Assert(super::prog::Anchor::Dollar { endonly: false }) => Some(19),
        Inst::Assert(super::prog::Anchor::DollarMultiline) => Some(20),
        Inst::Class(i) => {
            if i as usize >= prog.classes.len() {
                return None;
            }
            let c = &prog.classes[i as usize];
            if c.class_op || !c.props.is_empty() {
                return None;
            }
            let neg = if c.negated { 0 } else { 1 };
            if matches!(c.in_place, InPlace::Minimum) && c.ranges.is_empty() {
                if c.bits == *prog.tables.cbits(crate::tables::Cbit::Digit) {
                    return Some(neg);
                }
                if c.bits == *prog.tables.cbits(crate::tables::Cbit::Space) {
                    return Some(2 + neg);
                }
                if c.bits == *prog.tables.cbits(crate::tables::Cbit::Word) {
                    return Some(4 + neg);
                }
                return None;
            }
            if matches!(c.in_place, InPlace::Never) {
                if c.bits == HSPACE_BITS {
                    return Some(12 + neg);
                }
                if c.bits == VSPACE_BITS {
                    return Some(14 + neg);
                }
            }
            None
        },
        _ => None,
    }
}

/// Whether the greedy `RepeatOne` at `pc` is one upstream's
/// auto-possessification makes possessive and cg-pcre2's declines
/// (ABI-029, #2240): the pass is on (`possess`, and no
/// `PCRE2_NO_AUTO_POSSESS` or `(*NO_AUTO_POSSESS)` in the program's
/// options), the item and what follows it (the next instruction, or the
/// item of a following repeat with a minimum of at least one) are types
/// [`upstream_type`] names, and `autoposstab` lists the pair. cg-pcre2
/// possessifies such a pair where the two types share no character, so
/// the repeat is still greedy only where they share one. It is an
/// accounting fact only: nothing proves it, and a repeat it misses pays a
/// match call for each give-back, as upstream's unpossessed loop does.
fn declined_at<U>(prog: &Program<U>, pc: usize, possess: bool) -> bool {
    let n = prog.insts.len();
    if !possess || prog.compile_options & crate::options::NO_AUTO_POSSESS != 0 || n < 3 || pc >= n - 2 {
        return false;
    }
    if !matches!(prog.insts[pc], Inst::RepeatOne { mode: super::prog::RepeatMode::Greedy, .. }) {
        return false;
    }
    let follower = match prog.insts[pc + 2] {
        Inst::RepeatOne { min, .. } => {
            if min == 0 || pc >= n - 3 {
                return false;
            }
            prog.insts[pc + 3]
        },
        f => f,
    };
    let (Some(row), Some(col)) = (upstream_type(prog, prog.insts[pc + 1]), upstream_type(prog, follower)) else {
        return false;
    };
    let tab = &crate::analysis::possess::AUTOPOSSTAB;
    row < tab.len() && col < tab[row].len() && tab[row][col] != 0
}

/// The decoded `RepeatOne`s ([`VerifiedProgram::rep_info`], #1879), one
/// entry per instruction: one step per instruction and a reservation
/// (PW8). The class runs are walked with a cursor, as both lists are in
/// instruction order. Each entry also carries [`declined_at`], with
/// `possess` ([`verify_compiled`]).
fn rep_info_of<U>(prog: &Program<U>, class_runs: &[u32], possess: bool, Tracked(m): Tracked<&mut Meter>) -> (r: Result<
    Vec<RepInfo>,
    VerifyError,
>)
    requires
        crate::vm::exec::runs_increasing(class_runs@),
    ensures
        r matches Ok(v) ==> rep_info_ok(prog, class_runs@, v@),
        r matches Err(e) ==> e == no_memory_spec(),
        final(m).n <= old(m).n + prog.insts@.len() + 1,
{
    let n = prog.insts.len();
    let mut out: Vec<RepInfo> = Vec::new();
    if reserve_exact_counted(&mut out, n, Tracked(m)).is_err() {
        return Err(no_memory());
    }
    let ghost runs = class_runs@;
    let mut j: usize = 0;
    let mut pc: usize = 0;
    let mut any = false;
    while pc < n
        invariant
            n == prog.insts@.len(),
            runs == class_runs@,
            pc <= n,
            out@.len() == pc,
            j <= runs.len(),
            crate::budget::spec_capacity(&out) >= n,
            crate::vm::exec::runs_increasing(runs),
            forall|k: int| 0 <= k < j ==> #[trigger] runs[k] < pc,
            j < runs.len() ==> runs[j as int] >= pc,
            forall|q: int| 0 <= q < pc && !((#[trigger] out@[q]).dec is Other) ==> rep_entry_ok(prog, runs, q, out@[q]),
            m.n <= old(m).n + 1 + pc,
        decreases n - pc,
    {
        proof {
            m.n = m.n + 1;
        }
        let slot = if j < class_runs.len() && class_runs[j] as usize == pc {
            Some(j)
        } else {
            None
        };
        proof {
            if slot is None {
                assert forall|k: int| 0 <= k < runs.len() implies #[trigger] runs[k] != pc by {
                    if k > j && j < runs.len() {
                        assert(runs[j as int] < runs[k]);
                    }
                }
            }
        }
        let mut e = rep_entry_at(prog, pc, slot, Ghost(runs));
        e.declined = declined_at(prog, pc, possess);
        if !matches!(e.dec, RepDec::Other) || e.declined {
            any = true;
        }
        if slot.is_some() {
            j += 1;
            proof {
                if j < runs.len() {
                    assert(runs[j - 1] < runs[j as int]);
                }
            }
        }
        let ghost before = out@;
        crate::budget::push_within(&mut out, e);
        proof {
            assert forall|q: int| 0 <= q < pc + 1 && !((#[trigger] out@[q]).dec is Other) implies rep_entry_ok(prog, runs, q, out@[q]) by {
                if q < pc {
                    assert(out@[q] == before[q]);
                }
            }
        }
        pc += 1;
    }
    // #2006: no decoded or declined entries leaves the table empty, so
    // that the machine's `RepeatOne` skips the lookup (`Machine::step`).
    if !any {
        proof {
            lemma_rep_info_empty(prog, runs);
        }
        return Ok(Vec::new());
    }
    proof {
        reveal(rep_info_ok);
    }
    Ok(out)
}

} // verus!

verus! {

impl<U> VerifiedProgram<U> {
    /// The backtracking JIT's cell (`bt.rs`).
    pub(crate) fn bt_cell(&self) -> &super::bt::BtCell<U> {
        &self.bt
    }
}

/// The class tables `a` are `b`'s: the same classes, each with the same
/// membership table.
pub(crate) open spec fn same_tables(a: Seq<ClassTable>, b: Seq<ClassTable>) -> bool {
    &&& a.len() == b.len()
    &&& forall|k: int| 0 <= k < a.len() ==> (#[trigger] a[k]).class == b[k].class && crate::compile::subset::same_class(b[k].low, a[k].low) && a[k].sorted == b[k].sorted
}

/// A copy of the class tables `v`; `None` when memory runs out.
fn copy_tables(v: &[ClassTable]) -> (r: Option<Vec<ClassTable>>)
    ensures
        r matches Some(w) ==> same_tables(w@, v@),
{
    let mut w: Vec<ClassTable> = Vec::new();
    if vec_try_reserve_exact(&mut w, v.len()).is_err() {
        return None;
    }
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v@.len(),
            w@.len() == i,
            forall|k: int| 0 <= k < i ==> (#[trigger] w@[k]).class == v@[k].class && crate::compile::subset::same_class(v@[k].low, w@[k].low) && w@[k].sorted == v@[k].sorted,
            crate::budget::spec_capacity(&w) >= v@.len(),
        decreases v@.len() - i,
    {
        let low = copy_class(&v[i].low)?;
        crate::budget::push_within(&mut w, ClassTable { class: v[i].class, low, sorted: v[i].sorted });
        i += 1;
    }
    Some(w)
}

impl<U: Copy> VerifiedProgram<U> {
    /// A copy of the verified program, with a JIT cell of its own, for a
    /// program with no names, group lists, caseless sets, verb names or
    /// callouts and the default tables, as a direct emit's is
    /// ([`copy_program`]); `None` for any other, and when memory runs out.
    /// It is the same program, with the same side tables, so it needs no
    /// verifying again.
    pub(crate) fn copy(&self) -> (r: Option<VerifiedProgram<U>>)
        ensures
            r matches Some(v) ==> {
                &&& crate::compile::subset::same_program(&self.program(), &v.program())
                &&& same_tables(v.tables(), self.tables())
                &&& v.runs() == self.runs()
                &&& v.spec_pos_regs() == self.spec_pos_regs()
                &&& v.spec_plan().same(self.spec_plan())
            },
    {
        proof {
            use_type_invariant(self);
        }
        let prog = copy_program(&self.prog)?;
        let class_low = copy_tables(self.class_low.as_slice())?;
        let class_runs = copy_vec(self.class_runs.as_slice())?;
        let pos_regs = copy_vec(self.pos_regs.as_slice())?;
        let plan = self.plan.copy()?;
        proof {
            let p = self.prog;
            lemma_same_wf(&p, &prog);
            let n = prog.insts@.len() as int;
            assert forall|k: int| 0 <= k < class_low@.len() implies {
                let t = #[trigger] class_low@[k];
                &&& t.class < prog.classes@.len()
                &&& low_of(prog.classes@[t.class as int], t.low)
                &&& (t.sorted ==> ranges_sorted(prog.classes@[t.class as int].ranges@))
            } by {
                let t = self.class_low@[k];
                assert(tables_ok_for(&p, self.class_low@));
                assert(t.class < p.classes@.len() && low_of(p.classes@[t.class as int], t.low));
                assert(t.sorted ==> ranges_sorted(p.classes@[t.class as int].ranges@));
                assert(crate::compile::subset::same_class(p.classes@[t.class as int], prog.classes@[t.class as int]));
                assert(crate::compile::subset::same_class(t.low, class_low@[k].low));
                assert forall|b: u8| #[trigger] low_bit(class_low@[k].low.bits, b) == low_member(prog.classes@[t.class as int], b as u32) by {
                    assert(low_bit(t.low.bits, b) == low_member(p.classes@[t.class as int], b as u32));
                }
            }
            assert(tables_ok_for(&prog, class_low@));
            assert(tables_sorted(class_low@)) by {
                assert(tables_sorted(self.class_low@));
                assert forall|j: int, k: int| 0 <= j < k < class_low@.len() implies #[trigger] class_low@[j].class <= #[trigger] class_low@[k].class by {
                    assert(self.class_low@[j].class <= self.class_low@[k].class);
                }
            }
            assert(tables_cover(&prog, class_low@, n)) by {
                assert(tables_cover(&p, self.class_low@, n));
                assert forall|pc: int, i: u32| pc < n && #[trigger] repeats_class(&prog, pc, i) && low_defined(prog.classes@[i as int]) implies exists|k: int|
                    0 <= k < class_low@.len() && #[trigger] class_low@[k].class == i by {
                    assert(crate::compile::subset::same_class(p.classes@[i as int], prog.classes@[i as int]));
                    assert(repeats_class(&p, pc, i));
                    assert(low_defined(p.classes@[i as int]));
                    let k = choose|k: int| 0 <= k < self.class_low@.len() && #[trigger] self.class_low@[k].class == i;
                    assert(class_low@[k].class == i);
                }
            }
        }
        // The decoded repeats again, for the copied program (#1879).
        let tracked mut m = Meter { n: 0 };
        proof {
            assert(crate::vm::exec::runs_increasing(class_runs@)) by {
                assert forall|j: int, k: int| 0 <= j < k < class_runs@.len() implies #[trigger] class_runs@[j] < #[trigger] class_runs@[k] by {
                    assert(runs_ok(&self.prog, self.class_runs@));
                }
            }
        }
        let possess = self.possess;
        let rep_info = match rep_info_of(&prog, class_runs.as_slice(), possess, Tracked(&mut m)) {
            Ok(v) => v,
            Err(_) => return None,
        };
        Some(VerifiedProgram { prog, plan, class_low, class_runs, pos_regs, rep_info, possess, bt: super::bt::new_cell() })
    }
}

} // verus!

impl<U> std::fmt::Debug for VerifiedProgram<U> {
    /// The program; the plan and the class tables follow from it.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("VerifiedProgram").field(&self.prog).finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Regex;
    use crate::options::{CASELESS, CompileOptions, UTF};

    /// `k` ranges of one code point each, every second one from `base`.
    fn spaced(k: u32, base: u32) -> Vec<(u32, u32)> {
        (0..k).map(|i| (base + 2 * i, base + 2 * i)).collect()
    }

    fn scan(ranges: &[(u32, u32)], c: u32) -> bool {
        ranges.iter().any(|&(lo, hi)| lo <= c && c <= hi)
    }

    /// The most ranges a binary search over `k` ranges reads:
    /// `floor(log2(k)) + 1`.
    fn log_bound(k: usize) -> u32 {
        usize::BITS - k.leading_zeros()
    }

    /// #2071: the search reads at most `log2(K) + 1` ranges for each
    /// character, where the scan read up to all `K`, and answers as the
    /// scan does, inside, between, before and after the ranges.
    #[test]
    fn search_reads_logarithmically_many_ranges() {
        for k in [1u32, 2, 3, 4, 8, 9, 10, 300, 3000] {
            let ranges = spaced(k, 0x100);
            let bound = log_bound(ranges.len());
            let mut worst = 0;
            for c in (0u32..0x100 + 2 * k + 4).chain([0xe9, 0x4e00, 0x10_ffff]) {
                let (hit, probes) = ranges_search(&ranges, c);
                assert_eq!(hit, scan(&ranges, c), "K = {k}, c = {c:#x}");
                assert!(
                    probes <= bound,
                    "K = {k}, c = {c:#x}: {probes} probes, bound {bound}"
                );
                worst = worst.max(probes);
            }
            assert_eq!(worst, bound, "K = {k}");
        }
        assert_eq!(log_bound(3000), 12);
        // Wider ranges, some of them adjacent-but-apart.
        let ranges = [
            (0x100, 0x17f),
            (0x181, 0x181),
            (0x200, 0x2ff),
            (0x400, 0x4ff),
            (0x1_0000, 0x10_ffff),
        ];
        assert!(ranges_sorted_exec(&ranges));
        for c in 0..0x2000u32 {
            assert_eq!(ranges_search(&ranges, c).0, scan(&ranges, c), "c = {c:#x}");
        }
    }

    /// #2539: a program compiled from the IR keeps no spare room in its
    /// instruction vector. The pattern takes the IR path, so its tier-up
    /// program reaches `fit_insts`; a direct emit's tier-up program is an
    /// exact copy and would pass without it.
    #[test]
    fn compiled_insts_have_no_spare_room() {
        let co = CompileOptions::default();
        let re = Regex::<u8>::new(b"(a|bc)+d", &co).unwrap();
        re.tier_up_for_tests();
        let insts = &re.program().vm().expect("a VM program").as_program().insts;
        assert_eq!(insts.capacity(), insts.len());
    }

    #[test]
    fn sorted_check() {
        assert!(ranges_sorted_exec(&[]));
        assert!(ranges_sorted_exec(&[(5, 5)]));
        assert!(ranges_sorted_exec(&[(1, 2), (4, 9)]));
        assert!(!ranges_sorted_exec(&[(1, 4), (4, 9)]), "overlap");
        assert!(!ranges_sorted_exec(&[(4, 9), (1, 2)]), "order");
        assert!(!ranges_sorted_exec(&[(9, 4)]), "reversed");
        assert!(
            !ranges_sorted_exec(&[(1, 2), (4, 9), (20, 30), (25, 26)]),
            "later overlap"
        );
    }

    fn tables_of(pattern: &str, options: u32) -> Vec<(usize, bool)> {
        let co = CompileOptions {
            options,
            ..CompileOptions::default()
        };
        let re = Regex::<u8>::new(pattern.as_bytes(), &co).unwrap();
        re.tier_up_for_tests();
        let vm = re.program().vm().expect("a VM program");
        vm.class_low()
            .iter()
            .map(|t| {
                (
                    vm.as_program().classes[t.class as usize].ranges.len(),
                    t.sorted,
                )
            })
            .collect()
    }

    /// #2071: the compiler emits each class's ranges sorted and apart, so
    /// every repeated class's table says so and `class_has` searches the
    /// large ones: the issue's classes, caseless ones, ones with ranges
    /// given out of order or overlapping, and negated ones.
    #[test]
    fn compiled_classes_are_sorted() {
        let big: String = (0..3000u32)
            .map(|i| format!("\\x{{{:x}}}", 0x100 + 2 * i))
            .collect();
        let big_rev: String = (0..300u32)
            .rev()
            .map(|i| format!("\\x{{{:x}}}", 0x400 + 3 * i))
            .collect();
        for (pattern, options) in [
            (format!("[^{big}]*+\\d"), UTF),
            (format!("[{big}]*+\\d"), UTF),
            (format!("[^{big_rev}]*+\\d"), UTF),
            (format!("[^{big_rev}]*+\\d"), UTF | CASELESS),
            ("[\\x{500}-\\x{600}\\x{100}-\\x{180}\\x{150}-\\x{300}\\x{700}]*+\\d".to_string(), UTF),
            ("[\\x{100}-\\x{24f}\\x{400}-\\x{4ff}k]*+\\d".to_string(), UTF | CASELESS),
            ("[\\x{100}\\x{102}\\x{104}\\x{106}\\x{108}\\x{10a}\\x{10c}\\x{10e}\\x{110}\\x{112}\\p{Greek}]*+\\d".to_string(), UTF),
        ] {
            let tables = tables_of(&pattern, options);
            assert!(!tables.is_empty(), "{pattern}: no class table");
            for (n, sorted) in tables {
                assert!(sorted, "{pattern}: a table with {n} ranges not sorted");
            }
            // #2335: `verify_compiled` sets `sorted` from the compiler's
            // proof, so the check is the oracle here, over every class.
            let co = CompileOptions {
                options,
                ..CompileOptions::default()
            };
            let re = Regex::<u8>::new(pattern.as_bytes(), &co).unwrap();
            re.tier_up_for_tests();
            let vm = re.program().vm().expect("a VM program");
            for c in &vm.as_program().classes {
                assert!(ranges_sorted_exec(&c.ranges), "{pattern}: a class's ranges not sorted");
            }
        }
    }

    fn is_match<U: crate::vm::CodeUnit>(re: &Regex<U>, subject: &[U]) -> bool {
        let mut state = crate::MatchState::new();
        let mut ov = vec![usize::MAX; 2 * (re.capture_count() as usize + 1)];
        let out = re
            .match_at(
                subject,
                0,
                &crate::options::MatchOptions::default(),
                &mut state,
                &mut ov,
            )
            .unwrap();
        out.status == crate::MatchStatus::Matched
    }

    /// #2071: the issue's pattern answers as before (no match), and a
    /// class above `SEARCH_ABOVE` ranges answers as a scan in UTF-8 and
    /// in the 16-bit library. `rep8`/`rep16` are repeated, so they have a
    /// side table and take `class_search` through `table_search`;
    /// `one8`/`one16` are lone classes, whose own table (#2336) sends
    /// `class_hit` to `class_search`.
    #[test]
    fn searched_class_answers() {
        let big: String = (0..3000u32)
            .map(|i| format!("\\x{{{:x}}}", 0x100 + 2 * i))
            .collect();
        let co = CompileOptions {
            options: UTF,
            ..CompileOptions::default()
        };
        let re = Regex::<u8>::new(format!("[^{big}]*+\\d").as_bytes(), &co).unwrap();
        let mut subject = "\u{e9}".repeat(1000);
        subject.push_str("\n1");
        assert!(!is_match(&re, subject.as_bytes()));
        let wide = |p: &str| -> Regex<u16> {
            Regex::<u16>::new(&p.encode_utf16().collect::<Vec<u16>>(), &co).unwrap()
        };
        let narrow = |p: &str| -> Regex<u8> { Regex::<u8>::new(p.as_bytes(), &co).unwrap() };
        let (rep8, one8) = (
            narrow(&format!("^[{big}]{{3}}+$")),
            narrow(&format!("^[^{big}]x")),
        );
        let (rep16, one16) = (
            wide(&format!("^[{big}]{{3}}+$")),
            wide(&format!("^[^{big}]x")),
        );
        for c in (0xf0u32..0x1800).chain([0x4e00, 0x1_0000, 0x10_ffff]) {
            let ch = char::from_u32(c).unwrap();
            let s: String = [ch; 3].iter().collect();
            let t: String = [ch, 'x'].iter().collect();
            let want = (0x100..0x100 + 2 * 3000).contains(&c) && c % 2 == 0;
            assert_eq!(
                is_match(&rep8, s.as_bytes()),
                want,
                "8-bit repeat, c = {c:#x}"
            );
            assert_eq!(
                is_match(&one8, t.as_bytes()),
                !want,
                "8-bit single, c = {c:#x}"
            );
            let s16: Vec<u16> = s.encode_utf16().collect();
            let t16: Vec<u16> = t.encode_utf16().collect();
            assert_eq!(is_match(&rep16, &s16), want, "16-bit repeat, c = {c:#x}");
            assert_eq!(is_match(&one16, &t16), !want, "16-bit single, c = {c:#x}");
        }
    }

    /// #2071, through the VM's own class dispatch: on the issue's
    /// 3000-range class, UTF-8's per-character step (`class_hit`) and the
    /// 16-bit library's run loop (`class_run`, `table_search`) read at
    /// most `floor(log2 3000) + 1 = 12` ranges per character, counted by
    /// `note_range_reads` on the scan and the search alike. So do a lone
    /// class and one in a group repeat, which `class_hit` tests one
    /// character at a time, through their own tables (#2336); a lone
    /// class of six ranges scans all six, which shows the scan is
    /// counted too.
    #[test]
    fn class_dispatch_reads_logarithmically_many_ranges() {
        const K: usize = 3000;
        const N: usize = 1000;
        const PER_CHAR: usize = 12;
        let big: String = (0..K)
            .map(|i| format!("\\x{{{:x}}}", 0x100 + 2 * i))
            .collect();
        let utf = CompileOptions {
            options: UTF,
            ..CompileOptions::default()
        };
        let plain = CompileOptions::default();
        let reads = |f: &dyn Fn() -> bool, want: bool, what: &str| -> usize {
            take_range_reads();
            assert_eq!(f(), want, "{what}");
            take_range_reads()
        };

        // UTF-8, `class_hit`: one search per character above 256.
        let re = Regex::<u8>::new(format!("^[^{big}]*+\\d").as_bytes(), &utf).unwrap();
        let mut subject = "\u{4e00}".repeat(N);
        subject.push_str("\n1");
        let n = reads(&|| is_match(&re, subject.as_bytes()), false, "UTF-8 run");
        assert!(
            (N..=PER_CHAR * (N + 2)).contains(&n),
            "UTF-8 class_hit read {n} ranges for {N} characters"
        );

        // 16-bit, no UTF, `class_run`: the same bound.
        let wide = |p: &str, co: &CompileOptions| -> Regex<u16> {
            Regex::<u16>::new(&p.encode_utf16().collect::<Vec<u16>>(), co).unwrap()
        };
        let re = wide(&format!("^[^{big}]{{0,8000}}+\\d"), &plain);
        let mut subject = vec![0x4e00u16; N];
        subject.extend("\n1".encode_utf16());
        let n = reads(&|| is_match(&re, &subject), false, "16-bit run");
        assert!(
            (N..=PER_CHAR * (N + 2)).contains(&n),
            "16-bit class_run read {n} ranges for {N} characters"
        );

        // #2336: a lone class, and one inside a group repeat or an
        // alternation, have a table of their own above `SEARCH_ABOVE`
        // ranges, so `class_hit` searches them too: at most 12 ranges
        // per character, where the scan read all 3000.
        let one8 = Regex::<u8>::new(format!("^[^{big}]x").as_bytes(), &utf).unwrap();
        let n = reads(
            &|| is_match(&one8, "\u{4e00}x".as_bytes()),
            true,
            "UTF-8 lone",
        );
        assert!((1..=PER_CHAR).contains(&n), "UTF-8 lone class read {n}");
        let one16 = wide(&format!("^[^{big}]x"), &plain);
        let n = reads(
            &|| is_match(&one16, &[0x4e00, u16::from(b'x')]),
            true,
            "16-bit lone",
        );
        assert!((1..=PER_CHAR).contains(&n), "16-bit lone class read {n}");
        // The issue's group repeat, unanchored, over U+00E9 (below 256,
        // but not in the bitmap of a class negated over ranges above
        // it): each attempt tests every character left, at most
        // `M (M + 1) / 2` tests in all, each reading at most 12 ranges
        // where the scan read 3000.
        const M: usize = 200;
        let group = Regex::<u8>::new(format!("(?:[^{big}]|y)*+\\d").as_bytes(), &utf).unwrap();
        let subject = "\u{e9}".repeat(M);
        let n = reads(
            &|| is_match(&group, subject.as_bytes()),
            false,
            "UTF-8 group",
        );
        assert!(
            (M..=PER_CHAR * (M + 1) * (M + 2) / 2).contains(&n),
            "UTF-8 group repeat read {n} ranges for {M} characters"
        );
        // A small class keeps the scan, which is counted too: all six
        // ranges for a character above them.
        let six: String = (0..6u32)
            .map(|i| format!("\\x{{{:x}}}", 0x100 + 2 * i))
            .collect();
        let small = Regex::<u8>::new(format!("^[^{six}]x").as_bytes(), &utf).unwrap();
        let n = reads(
            &|| is_match(&small, "\u{4e00}x".as_bytes()),
            true,
            "UTF-8 small lone",
        );
        assert_eq!(n, 6, "UTF-8 small lone class scan");
    }

    /// #2336: a class no `RepeatOne` repeats gets a table above
    /// `SEARCH_ABOVE` ranges, saying its ranges are sorted; a repeated
    /// one keeps the single table its repeat gives it, and a small one
    /// gets none.
    #[test]
    fn lone_classes_get_tables() {
        let big: String = (0..300u32)
            .map(|i| format!("\\x{{{:x}}}", 0x100 + 2 * i))
            .collect();
        let seven: String = (0..7u32)
            .map(|i| format!("\\x{{{:x}}}", 0x100 + 2 * i))
            .collect();
        let six: String = (0..6u32)
            .map(|i| format!("\\x{{{:x}}}", 0x100 + 2 * i))
            .collect();
        for (pattern, want) in [
            (format!("^[^{big}]x"), vec![(300, true)]),
            (format!("(?:[^{big}]|y)*+\\d"), vec![(300, true)]),
            (format!("[{seven}]x"), vec![(7, true)]),
            (format!("[{six}]x"), vec![]),
            (format!("[{big}]*+x"), vec![(300, true)]),
            (format!("[{big}]*+[{big}]"), vec![(300, true), (300, true)]),
        ] {
            assert_eq!(tables_of(&pattern, UTF), want, "{pattern}");
        }
    }
}
