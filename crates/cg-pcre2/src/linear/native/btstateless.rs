//! BT-stateless (#2196, verus/theorems/JIT1-bt-stateless.md): native code
//! for a program with no state item, lookaround, group, verb, caseless
//! backreference, condition, counted group's test, empty-iteration check
//! or `(*ACCEPT)`: a `spec::specified` program, every instruction a local
//! item, an anchor, a word boundary or a control item, and every
//! `RepeatOne` over a local item that moves.
//!
//! `vm::bt::bt_scan` took only programs with at least one of those
//! (`stateful || look`), because `exec::exec_attempt` promises more of a
//! specified program's attempt than of any other: `vm_run`'s answer, and
//! that its run stayed within `inspected.right` (VS7, `exec::attempt_ran`),
//! which the lazy `PCRE2_MATCH_INVALID_UTF` search relies on. A native
//! attempt has the state model's answer (`exec::attempt_ran_c`, JS3') but
//! not how far it read.
//!
//! So a specified program takes the native search routes only
//! (`bt::native_search`, `bt::native_search_ov`), whose answers are the
//! state model's over every start (`attempt_ran_c`, `bt::fails_at`) and
//! carry no `inspected` clause; every specified program is
//! `spec::specified_c` ([`lemma_stateless_scan`]). Its per-attempt route
//! (`bt::native_attempt`, `bt::native_memo`) bails, through the code's
//! flag `Bt::stateless`, and the VM runs the attempt as before. No new
//! template, form, operand or checker fact: the code is the code the
//! emitter lays out for the program's captured twin, minus the group's
//! words.

use vstd::prelude::*;

use crate::vm::prog::{Inst, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{local_item, moves, rep_local, specified, specified_c, specified_inst};

verus! {

/// A local item [`stateless_x`] takes, alone (`rep == false`) or as a
/// `RepeatOne`'s item (`rep`, where a literal must move: `spec::moves`):
/// a character, class or literal test, or a property whose operand
/// converts (`btprop::prop_item`).
pub(crate) open spec fn sl_item<U>(p: Program<U>, inst: Inst, rep: bool) -> bool {
    match inst {
        Inst::Char(_) | Inst::CharCaseless(..) | Inst::NotChar(_) | Inst::NotCharCaseless(..) | Inst::Any | Inst::AnyUnit
        | Inst::Class(_) | Inst::AnyNotNewline | Inst::CaselessSet(_) => true,
        Inst::Literal(l) => !rep || ((l as int) < p.literals@.len() && p.literals@[l as int]@.len() > 0),
        Inst::Prop { .. } => super::btprop::prop_item(inst),
        _ => false,
    }
}

/// The instruction at `i` is one a specified program has
/// ([`lemma_stateless_scan`]): a local item, an anchor, a word boundary,
/// a control item, or a `RepeatOne` over a local item that moves.
pub(crate) open spec fn sl_at<U>(p: Program<U>, i: int) -> bool {
    match p.insts@[i] {
        Inst::RepeatOne { .. } => i + 1 < p.insts@.len() && i + 2 <= usize::MAX && sl_item(p, p.insts@[i + 1], true),
        Inst::Assert(_) | Inst::WordBoundary { .. } | Inst::UcpWordBoundary { .. } | Inst::Jump(_) | Inst::Split { .. }
        | Inst::Fail | Inst::Match => true,
        inst => sl_item(p, inst, false),
    }
}

/// Every instruction of `p` is [`sl_at`]: `p` is specified
/// ([`lemma_stateless_specified`]).
pub(crate) open spec fn stateless<U>(p: Program<U>) -> bool {
    forall|i: int| 0 <= i < p.insts@.len() ==> #[trigger] sl_at(p, i)
}

/// [`sl_item`], computed.
fn sl_item_x<U>(p: &Program<U>, inst: Inst, rep: bool) -> (r: bool)
    ensures
        r == sl_item(*p, inst, rep),
{
    match inst {
        Inst::Char(_) | Inst::CharCaseless(..) | Inst::NotChar(_) | Inst::NotCharCaseless(..) | Inst::Any | Inst::AnyUnit
        | Inst::Class(_) | Inst::AnyNotNewline | Inst::CaselessSet(_) => true,
        Inst::Literal(l) => !rep || ((l as usize) < p.literals.len() && p.literals[l as usize].len() > 0),
        Inst::Prop { .. } => super::btprop::prop_item_x(inst),
        _ => false,
    }
}

/// [`sl_at`], computed.
fn sl_at_x<U>(p: &Program<U>, i: usize) -> (r: bool)
    requires
        i < p.insts@.len(),
    ensures
        r == sl_at(*p, i as int),
{
    match p.insts[i] {
        Inst::RepeatOne { .. } => i < usize::MAX - 1 && i + 1 < p.insts.len() && sl_item_x(p, p.insts[i + 1], true),
        Inst::Assert(_) | Inst::WordBoundary { .. } | Inst::UcpWordBoundary { .. } | Inst::Jump(_) | Inst::Split { .. }
        | Inst::Fail | Inst::Match => true,
        inst => sl_item_x(p, inst, false),
    }
}

/// [`stateless`], computed: one pass over the program.
pub(crate) fn stateless_x<U>(p: &Program<U>) -> (r: bool)
    ensures
        r == stateless(*p),
{
    let n = p.insts.len();
    let mut i = 0;
    while i < n
        invariant
            n == p.insts@.len(),
            i <= n,
            forall|j: int| 0 <= j < i ==> #[trigger] sl_at(*p, j),
        decreases n - i,
    {
        if !sl_at_x(p, i) {
            assert(!sl_at(*p, i as int));
            return false;
        }
        i += 1;
    }
    true
}

/// A [`stateless`] program is specified.
pub(crate) proof fn lemma_stateless_specified<U>(p: Program<U>)
    requires
        stateless(p),
    ensures
        specified(p),
{
    reveal(specified);
    reveal(rep_local);
    assert forall|i: int| 0 <= i < p.insts@.len() implies specified_inst(#[trigger] p.insts@[i]) && (p.insts@[i] is RepeatOne
        ==> rep_local(p, i)) by {
        assert(sl_at(p, i));
        if p.insts@[i] is RepeatOne {
            let item = p.insts@[i + 1];
            assert(sl_item(p, item, true));
            assert(local_item(item));
            assert(moves(p, item));
        } else if p.insts@[i] is Prop {
            reveal(crate::vm::spec_prop::prop_local);
        }
    }
}

/// What `vm::bt::bt_scan` ensures of a program it takes, for a specified
/// one: `specified_c` (every specified instruction is one of its kinds),
/// no mark-setting verb, `spec::plain` (no verb, condition, counted
/// group's test, recursion, assertion condition, `(*ACCEPT)`, non-atomic
/// lookaround, script run's check or `\X`), and no script run's check.
pub(crate) proof fn lemma_stateless_scan<U>(p: Program<U>)
    requires
        specified(p),
    ensures
        specified_c(p),
        crate::vm::spec::no_mark(p),
        crate::vm::spec::plain(p),
        crate::vm::spec::no_sr(p),
{
    reveal(specified);
    reveal(specified_c);
    assert forall|k: int| 0 <= k < p.insts@.len() implies specified_inst(#[trigger] p.insts@[k]) && !(p.insts@[k] is Verb)
        && !(p.insts@[k] is LookStart) && !(p.insts@[k] is Cond) && !(p.insts@[k] is Repeat) && !(p.insts@[k] is NullCheck)
        && !(p.insts@[k] is Recurse) && !(p.insts@[k] is GroupEnd) && !(p.insts@[k] is ScriptRun) && !(
    p.insts@[k] is ExtGrapheme) by {
        assert(specified_inst(p.insts@[k]));
        if p.insts@[k] is Prop {
            reveal(crate::vm::spec_prop::prop_local);
        }
    }
    assert(crate::vm::spec::no_mark(p));
    assert(crate::vm::spec::no_verb(p));
    assert(crate::vm::spec::no_cond(p));
    assert(crate::vm::spec::no_count(p));
    assert(crate::vm::spec::no_recurse(p));
    assert(crate::vm::spec::no_look_c(p));
    assert(crate::vm::spec::no_accept(p));
    assert(crate::vm::spec_napl::no_na(p));
    assert(crate::vm::spec::no_sr(p));
    assert(crate::vm::spec::no_xg(p));
}

/// [`stateless_x`] for `vm::bt::bt_scan`'s last line (BT-stateless): a
/// [`stateless`] program, with what the scan ensures of the programs it
/// takes ([`lemma_stateless_scan`]).
pub(crate) fn stateless_scan_x<U>(p: &Program<U>) -> (r: bool)
    ensures
        r == stateless(*p),
        r ==> specified(*p) && specified_c(*p) && crate::vm::spec::no_mark(*p) && crate::vm::spec::plain(*p)
            && crate::vm::spec::no_sr(*p),
{
    let r = stateless_x(p);
    proof {
        if r {
            lemma_stateless_specified(*p);
            lemma_stateless_scan(*p);
        }
    }
    r
}

} // verus!
