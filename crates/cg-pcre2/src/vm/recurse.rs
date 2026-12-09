//! Recursion, subroutine calls and conditionals for the VM (design 4.3).
//!
//! [`step`] runs `Recurse`, `GroupEnd` and `Cond`; [`backtrack`] handles
//! [`GroupKind::Recurse`] frames. A call is data on the budgeted stacks,
//! never native recursion (design 6 rule 5):
//!
//! - **Call.** `Recurse` pushes a call record on the ext stack (the group,
//!   the return address, the call position, the enclosing record, the
//!   return list, `capture_last`, the furthest position used, then every
//!   capture slot and register),
//!   pushes a call frame whose `aux` is the record's index, makes the
//!   record the innermost recursion (`MatchState::recursion`) and jumps
//!   to the group.
//! - **Return.** `GroupEnd` for the group of the innermost recursion
//!   pushes a return frame, restores the caller's slots (except the groups
//!   in the 10.47 return list), registers and `capture_last` through the
//!   trail, makes the enclosing record innermost and continues after the
//!   `Recurse`. Otherwise `GroupEnd` does nothing. A group's `GroupEnd`
//!   comes before its `Capture`, so a return does not capture the group,
//!   as upstream.
//! - **Backtracking.** Recursion is not atomic (10.30 and later): the call's
//!   choice points stay below the return frame. Popping the return frame
//!   re-enters the recursion; popping the call frame means the recursion
//!   has no more ways to match, so its record is dropped.
//! - **Loop check.** A call into group `n` at the position where the
//!   innermost active recursion into `n` started, with the furthest
//!   position used (upstream's `last_used_ptr`: the furthest position a
//!   failure, an assertion's end or a `\b` look-ahead reached, where a
//!   failing one-character item counts the character it tested) unchanged
//!   since that call, is `PCRE2_ERROR_RECURSELOOP`, unless
//!   `PCRE2_DISABLE_RECURSELOOP_CHECK`. `MatchState::innermost` names
//!   that recursion for each group, and each record keeps the one it
//!   replaced, so the check is one lookup rather than a walk up the chain
//!   of calls (#288). Every change of `MatchState::recursion` updates it
//!   for the record's group.
//!
//! An atomic group or assertion that ends cuts only frames pushed inside
//! it, and a call made inside it has returned by then, so a cut never
//! removes the call frame of an active recursion.
//!
//! Verbs (`verbs.rs`) tell call frames from return frames by the
//! instruction at their `pc`: `(*ACCEPT)` in a recursion continues at the
//! group's `GroupEnd`, and the other verbs stop at the call frame.

// Verus does not support `while let` or let chains, so the verified code
// here writes them as `loop` with `let`-`else` and as nested `if`s.
#![allow(clippy::while_let_loop, clippy::collapsible_if)]

use cg_pcre2_syntax::codes;

#[cfg(verus_keep_ghost)]
use super::exec::cond_r_pre;
#[cfg(verus_keep_ghost)]
use super::exec::limit_code;
use super::exec::{Backtrack, CodeUnit, Machine, Step};
#[cfg(verus_keep_ghost)]
use super::exec::{heap_reached, lemma_snaps_kept_chain, lemma_wrote_snaps, snaps_of};
#[cfg(verus_keep_ghost)]
use super::exec::{pos_reg, rec_inst, slot_within};
use super::prog::{Condition, Inst, Program};
#[cfg(verus_keep_ghost)]
use super::spec::marks_sorted;
#[cfg(verus_keep_ghost)]
use super::spec::{
    ChoiceC, Config, call_cost, calls_c, in_list, lemma_rec_open, lemma_rec_open_ret, rec_open,
    ret_cost, ret_slots,
};
#[cfg(verus_keep_ghost)]
use super::spec::{cond_holds_c, cond_inst, group_any_c, group_set_c, lemma_cond_same};
#[cfg(verus_keep_ghost)]
use super::spec::{cond_next_r, cond_r_inst, rec_group_c};
#[cfg(verus_keep_ghost)]
use super::stack::Undo;
#[cfg(verus_keep_ghost)]
use super::stack::lemma_mul_le;
use super::stack::{Frame, GroupKind, MatchState, layouts};
#[cfg(verus_keep_ghost)]
use super::witness::{excluded, returns_after};
#[cfg(verus_keep_ghost)]
use crate::budget;
#[cfg(verus_keep_ghost)]
use vstd::layout::size_of as spec_size_of;
use vstd::prelude::*;

verus! {


const INTERNAL: i32 = codes::ERROR_INTERNAL;

/// "None" in a call record word (positions are below `usize::MAX`).
pub(crate) const NONE: usize = usize::MAX;

// Call record layout on the ext stack, from the record's index.
pub(crate) const GROUP: usize = 0;
pub(crate) const RETURN_PC: usize = 1;
pub(crate) const CALL_POS: usize = 2;
pub(crate) const PARENT: usize = 3;
pub(crate) const RETURNS: usize = 4;
pub(crate) const CAPTURE_LAST: usize = 5;
pub(crate) const LAST_USED: usize = 6;
pub(crate) const PREV_SAME: usize = 7;
/// The saved slots, then the saved registers, start here.
pub(crate) const SAVED: usize = 8;

/// The fixed part of a call record.
#[derive(Clone, Copy, Debug)]
struct Record {
    group: u32,
    return_pc: usize,
    parent: Option<usize>,
    returns: Option<usize>,
    capture_last: u32,
    /// The innermost active recursion into the same group when this one
    /// was called.
    prev_same: Option<usize>,
}

/// The words of a call record that backtracking reads ([`record_back`]).
#[derive(Clone, Copy, Debug)]
struct BackRecord {
    group: u32,
    parent: Option<usize>,
    prev_same: Option<usize>,
}

// ---- the ext stack's typing (verus/theorems/T4a.md) ----
//
// The ext stack's words are untyped. What a recursion's restore reads back
// is typed here instead: every record the innermost recursion or a
// recursion frame names, and every parent record above one, saves its slots
// unset or inside the subject and its position registers inside it, as
// `call` wrote them (OV1). A record sits at the index that names it, so the
// layout needs no alignment, and words pushed above the last record (a
// record being written, the restore's parked slots) leave it as it was.

/// The words a call record takes: the header, then `s` slots and `g`
/// registers.
pub(crate) closed spec fn rec_size(s: nat, g: nat) -> int {
    SAVED + s + g
}

/// The record at `b` lies in `ext`, and saves every slot unset or at most
/// `n` and every position register (`t`) at most `n` (OV1).
pub(crate) closed spec fn rec_typed(ext: Seq<usize>, b: int, s: nat, g: nat, t: Seq<bool>, n: int) -> bool {
    &&& 0 <= b
    &&& b + rec_size(s, g) <= ext.len()
    &&& forall|j: int| b + SAVED <= j < b + SAVED + s ==> slot_within(opt_spec(#[trigger] ext[j]), n)
    &&& forall|j: int|
        b + SAVED + s <= j < b + rec_size(s, g) && pos_reg(t, j - (b + SAVED + s)) ==> #[trigger] ext[j] <= n
}

/// The header of the record at `b` says where the call returns: after a
/// `Recurse` into the record's group (the return address, `RETURN_PC`,
/// is that instruction's index plus one), and the call position is inside
/// the subject.
pub(crate) closed spec fn rec_header<U>(p: &Program<U>, ext: Seq<usize>, b: int, n: int) -> bool {
    let rp = ext[b + RETURN_PC] as int;
    &&& 1 <= rp <= p.insts@.len()
    &&& p.insts@[rp - 1] matches Inst::Recurse { group, .. } && group as int == ext[b + GROUP] as int
    &&& ext[b + CALL_POS] <= n
}

/// The record `o` names, if any, is typed and its header says where the
/// call returns ([`rec_header`]), and so is its chain of parents, each
/// parent lying wholly below its child.
pub(crate) closed spec fn chain_ok<U>(p: &Program<U>, ext: Seq<usize>, o: Option<usize>, s: nat, g: nat, t: Seq<bool>, n: int) -> bool
    decreases (match o {
        Some(b) => b as int + 1,
        None => 0int,
    }),
{
    match o {
        None => true,
        Some(b) => {
            &&& rec_typed(ext, b as int, s, g, t, n)
            &&& rec_header(p, ext, b as int, n)
            &&& match opt_spec(ext[b + PARENT]) {
                None => true,
                Some(q) => q + rec_size(s, g) <= b && chain_ok(p, ext, Some(q), s, g, t, n),
            }
        },
    }
}

/// A recursion frame (a call or a return frame).
pub(crate) open spec fn is_rec(f: Frame) -> bool {
    f matches Frame::Group { kind: GroupKind::Recurse, .. }
}

/// A frame's instruction.
pub(crate) open spec fn pc_of(f: Frame) -> u32 {
    match f {
        Frame::Choice { pc, .. } => pc,
        Frame::Group { pc, .. } => pc,
        Frame::Repeat { pc, .. } => pc,
        Frame::Memo { pc, .. } => pc,
    }
}

/// A group frame's `aux` (a recursion frame's record index).
pub(crate) open spec fn aux_of(f: Frame) -> usize {
    match f {
        Frame::Group { aux, .. } => aux,
        _ => 0,
    }
}

/// A recursion frame at `pc` is a call frame: its instruction is the
/// `Recurse`, and popping it drops its record (`backtrack`).
pub(crate) open spec fn calls<U>(p: &Program<U>, pc: u32) -> bool {
    (pc as int) < p.insts@.len() && p.insts@[pc as int] is Recurse
}

/// A return frame at `pc` names the record at `aux`: its instruction is
/// the `GroupEnd` of the record's group.
pub(crate) closed spec fn returns_to<U>(p: &Program<U>, ext: Seq<usize>, pc: u32, aux: usize) -> bool {
    &&& (pc as int) < p.insts@.len()
    &&& p.insts@[pc as int] matches Inst::GroupEnd { group } && group as int == ext[aux + GROUP] as int
}

/// A recursion frame at `pc` naming the record at `aux` may sit on
/// `stack`: the record is typed; a call frame's record returns after the
/// frame's `Recurse` and lies above every record a frame of `stack` names,
/// so popping the call frame, which drops its record, leaves theirs; and a
/// return frame is at its record's group's `GroupEnd`.
pub(crate) closed spec fn rec_frame_ok<U>(
    p: &Program<U>,
    ext: Seq<usize>,
    stack: Seq<Frame>,
    pc: u32,
    aux: usize,
    s: nat,
    g: nat,
    t: Seq<bool>,
    n: int,
) -> bool {
    &&& chain_ok(p, ext, Some(aux), s, g, t, n)
    &&& calls(p, pc) ==> ext[aux + RETURN_PC] == pc + 1
    &&& !calls(p, pc) ==> returns_to(p, ext, pc, aux)
    &&& calls(p, pc) ==> forall|i: int|
        0 <= i < stack.len() && is_rec(#[trigger] stack[i]) ==> aux_of(stack[i]) + rec_size(s, g) <= aux
}

/// The ext stack is typed for the machine: the innermost recursion's chain
/// is typed, and every recursion frame may sit on the frames below it
/// ([`rec_frame_ok`]).
pub(crate) closed spec fn ext_ok<U>(
    p: &Program<U>,
    ext: Seq<usize>,
    stack: Seq<Frame>,
    rec: Option<usize>,
    s: nat,
    g: nat,
    t: Seq<bool>,
    n: int,
) -> bool {
    &&& chain_ok(p, ext, rec, s, g, t, n)
    &&& forall|j: int|
        0 <= j < stack.len() && is_rec(#[trigger] stack[j]) ==> rec_frame_ok(
            p,
            ext,
            stack.subrange(0, j),
            pc_of(stack[j]),
            aux_of(stack[j]),
            s,
            g,
            t,
            n,
        )
}

/// `a` and `b` have the same first `k` words.
pub(crate) open spec fn agree(a: Seq<usize>, b: Seq<usize>, k: int) -> bool {
    &&& 0 <= k <= a.len()
    &&& k <= b.len()
    &&& forall|j: int| 0 <= j < k ==> #[trigger] a[j] == b[j]
}

/// A chain that lies below `k` reads only words below `k`.
proof fn lemma_chain_agree<U>(p: &Program<U>, a: Seq<usize>, b: Seq<usize>, k: int, o: Option<usize>, s: nat, g: nat, t: Seq<bool>, n: int)
    requires
        chain_ok(p, a, o, s, g, t, n),
        agree(a, b, k),
        o matches Some(x) ==> x + rec_size(s, g) <= k,
    ensures
        chain_ok(p, b, o, s, g, t, n),
    decreases (match o {
        Some(x) => x as int + 1,
        None => 0int,
    }),
{
    if let Some(x) = o {
        assert(b[x + PARENT] == a[x + PARENT]);
        assert(b[x + GROUP] == a[x + GROUP]);
        assert(b[x + RETURN_PC] == a[x + RETURN_PC]);
        assert(b[x + CALL_POS] == a[x + CALL_POS]);
        assert forall|j: int| x + SAVED <= j < x + SAVED + s implies slot_within(opt_spec(#[trigger] b[j]), n) by {
            assert(a[j] == b[j]);
        }
        assert forall|j: int|
            x + SAVED + s <= j < x + rec_size(s, g) && pos_reg(t, j - (x + SAVED + s)) implies #[trigger] b[j] <= n by {
            assert(a[j] == b[j]);
        }
        if let Some(q) = opt_spec(a[x + PARENT]) {
            lemma_chain_agree(p, a, b, k, Some(q), s, g, t, n);
        }
    }
}

/// A typed chain lies in `ext`.
proof fn lemma_chain_len<U>(p: &Program<U>, ext: Seq<usize>, o: Option<usize>, s: nat, g: nat, t: Seq<bool>, n: int)
    requires
        chain_ok(p, ext, o, s, g, t, n),
    ensures
        o matches Some(x) ==> x + rec_size(s, g) <= ext.len(),
{
}

/// Words pushed above the records keep the ext stack typed.
pub(crate) proof fn lemma_ext_grow<U>(
    p: &Program<U>,
    a: Seq<usize>,
    b: Seq<usize>,
    stack: Seq<Frame>,
    rec: Option<usize>,
    s: nat,
    g: nat,
    t: Seq<bool>,
    n: int,
)
    requires
        ext_ok(p, a, stack, rec, s, g, t, n),
        agree(a, b, a.len() as int),
    ensures
        ext_ok(p, b, stack, rec, s, g, t, n),
{
    lemma_chain_len(p, a, rec, s, g, t, n);
    lemma_chain_agree(p, a, b, a.len() as int, rec, s, g, t, n);
    assert forall|j: int| 0 <= j < stack.len() && is_rec(#[trigger] stack[j]) implies rec_frame_ok(
        p,
        b,
        stack.subrange(0, j),
        pc_of(stack[j]),
        aux_of(stack[j]),
        s,
        g,
        t,
        n,
    ) by {
        lemma_chain_len(p, a, Some(aux_of(stack[j])), s, g, t, n);
        lemma_chain_agree(p, a, b, a.len() as int, Some(aux_of(stack[j])), s, g, t, n);
    }
}

/// A frame that may sit on the stack keeps it typed when pushed.
pub(crate) proof fn lemma_ext_push_frame<U>(
    p: &Program<U>,
    ext: Seq<usize>,
    stack: Seq<Frame>,
    f: Frame,
    rec: Option<usize>,
    s: nat,
    g: nat,
    t: Seq<bool>,
    n: int,
)
    requires
        ext_ok(p, ext, stack, rec, s, g, t, n),
        is_rec(f) ==> rec_frame_ok(p, ext, stack, pc_of(f), aux_of(f), s, g, t, n),
    ensures
        ext_ok(p, ext, stack.push(f), rec, s, g, t, n),
{
    let st = stack.push(f);
    assert forall|j: int| 0 <= j < st.len() && is_rec(#[trigger] st[j]) implies rec_frame_ok(
        p,
        ext,
        st.subrange(0, j),
        pc_of(st[j]),
        aux_of(st[j]),
        s,
        g,
        t,
        n,
    ) by {
        if j < stack.len() {
            assert(st[j] == stack[j]);
            assert(st.subrange(0, j) =~= stack.subrange(0, j));
        } else {
            assert(st.subrange(0, j) =~= stack);
        }
    }
}

/// A prefix of the stack keeps it typed; the top frame, popped, may sit on
/// the rest.
pub(crate) proof fn lemma_ext_prefix<U>(
    p: &Program<U>,
    ext: Seq<usize>,
    stack: Seq<Frame>,
    k: int,
    rec: Option<usize>,
    s: nat,
    g: nat,
    t: Seq<bool>,
    n: int,
)
    requires
        ext_ok(p, ext, stack, rec, s, g, t, n),
        0 <= k <= stack.len(),
    ensures
        ext_ok(p, ext, stack.subrange(0, k), rec, s, g, t, n),
        k < stack.len() && is_rec(stack[k]) ==> rec_frame_ok(
            p,
            ext,
            stack.subrange(0, k),
            pc_of(stack[k]),
            aux_of(stack[k]),
            s,
            g,
            t,
            n,
        ),
{
    let st = stack.subrange(0, k);
    assert forall|j: int| 0 <= j < st.len() && is_rec(#[trigger] st[j]) implies rec_frame_ok(
        p,
        ext,
        st.subrange(0, j),
        pc_of(st[j]),
        aux_of(st[j]),
        s,
        g,
        t,
        n,
    ) by {
        assert(st[j] == stack[j]);
        assert(st.subrange(0, j) =~= stack.subrange(0, j));
    }
    if k < stack.len() && is_rec(stack[k]) {
        assert(is_rec(stack[k]));
    }
}

/// [`lemma_ext_prefix`] for a pop: the stack without its top frame is
/// typed, and the top frame may sit on it.
pub(crate) proof fn lemma_ext_pop<U>(
    p: &Program<U>,
    ext: Seq<usize>,
    stack: Seq<Frame>,
    rec: Option<usize>,
    s: nat,
    g: nat,
    t: Seq<bool>,
    n: int,
)
    requires
        ext_ok(p, ext, stack, rec, s, g, t, n),
        stack.len() > 0,
    ensures
        ext_ok(p, ext, stack.drop_last(), rec, s, g, t, n),
        is_rec(stack.last()) ==> rec_frame_ok(p, ext, stack.drop_last(), pc_of(stack.last()), aux_of(stack.last()), s, g, t, n),
{
    lemma_ext_prefix(p, ext, stack, stack.len() - 1, rec, s, g, t, n);
    assert(stack.drop_last() =~= stack.subrange(0, stack.len() - 1));
}

/// Replacing frames that are not recursion frames by frames that are not
/// either keeps the stack typed.
pub(crate) proof fn lemma_ext_same_rec<U>(
    p: &Program<U>,
    ext: Seq<usize>,
    a: Seq<Frame>,
    b: Seq<Frame>,
    rec: Option<usize>,
    s: nat,
    g: nat,
    t: Seq<bool>,
    n: int,
)
    requires
        ext_ok(p, ext, a, rec, s, g, t, n),
        a.len() == b.len(),
        forall|j: int| 0 <= j < a.len() ==> #[trigger] b[j] == a[j] || (!is_rec(a[j]) && !is_rec(b[j])),
    ensures
        ext_ok(p, ext, b, rec, s, g, t, n),
{
    assert forall|j: int| 0 <= j < b.len() && is_rec(#[trigger] b[j]) implies rec_frame_ok(
        p,
        ext,
        b.subrange(0, j),
        pc_of(b[j]),
        aux_of(b[j]),
        s,
        g,
        t,
        n,
    ) by {
        assert(b[j] == a[j]);
        assert(is_rec(a[j]));
        let sb = b.subrange(0, j);
        let sa = a.subrange(0, j);
        assert(rec_frame_ok(p, ext, sa, pc_of(a[j]), aux_of(a[j]), s, g, t, n));
        if calls(p, pc_of(b[j])) {
            assert forall|i: int| 0 <= i < sb.len() && is_rec(#[trigger] sb[i]) implies aux_of(sb[i]) + rec_size(s, g)
                <= aux_of(b[j]) by {
                assert(sb[i] == b[i]);
                assert(sa[i] == a[i]);
                assert(b[i] == a[i]);
                assert(is_rec(sa[i]));
            }
        }
    }
}

/// The innermost recursion may name any typed chain.
pub(crate) proof fn lemma_ext_rec<U>(
    p: &Program<U>,
    ext: Seq<usize>,
    stack: Seq<Frame>,
    a: Option<usize>,
    b: Option<usize>,
    s: nat,
    g: nat,
    t: Seq<bool>,
    n: int,
)
    requires
        ext_ok(p, ext, stack, a, s, g, t, n),
        chain_ok(p, ext, b, s, g, t, n),
    ensures
        ext_ok(p, ext, stack, b, s, g, t, n),
{
}

/// An empty ext stack and backtrack stack are typed.
pub(crate) proof fn lemma_ext_empty<U>(p: &Program<U>, ext: Seq<usize>, s: nat, g: nat, t: Seq<bool>, n: int)
    ensures
        ext_ok(p, ext, Seq::<Frame>::empty(), None, s, g, t, n),
{
}

// ---- the state model's recursion (VS-recurse-b, verus/theorems/VS4l.md) ----
//
// The state model keeps no recursion register and no records: it finds the
// innermost open call on its stack of choice points (`spec::rec_open`) and
// reads the caller's state from that call's mark. `rec_inv` ties the VM's
// register and records to those marks, so that what `group_end` and
// `restore` read back is what `spec::ret_step` and `spec::ret_config` say.

/// A slot as a record saves it, as the state model's slots see it.
pub(crate) open spec fn word_slot(w: usize) -> Option<int> {
    match opt_spec(w) {
        Some(v) => Some(v as int),
        None => None,
    }
}

/// The word a call record keeps for its return list (`RETURNS`).
pub(crate) open spec fn ret_word(r: Option<u32>) -> Option<usize> {
    match r {
        Some(l) => opt_spec(l as usize),
        None => None,
    }
}

/// A record's size: its header, then its slots and registers.
pub(crate) proof fn lemma_rec_size(s: nat, g: nat)
    ensures
        rec_size(s, g) == SAVED + s + g,
{
}

/// A register as a record saves it, as the state model's registers see it
/// (a function of its own, so that the record's quantifiers trigger on it
/// and not on every word of the ext stack).
pub(crate) open spec fn reg_word(w: usize) -> int {
    w as int
}

/// The record the frame at `k` of `st` names, or none when `k` is -1 (no
/// open call).
pub(crate) open spec fn rec_of(st: Seq<Frame>, k: int) -> Option<usize> {
    if 0 <= k < st.len() {
        Some(aux_of(st[k]))
    } else {
        None
    }
}

/// The record at `b` saved the state `x`: its `s` slots and `g`
/// registers.
pub(crate) open spec fn saved_ok(ext: Seq<usize>, b: int, x: Config, s: nat, g: nat) -> bool {
    &&& x.slots.len() == s
    &&& x.regs.len() == g
    &&& 0 <= b
    &&& b + rec_size(s, g) <= ext.len()
    &&& forall|j: int| b + SAVED <= j < b + SAVED + s ==> #[trigger] word_slot(ext[j]) == x.slots[j - (b + SAVED)]
    &&& forall|j: int| b + SAVED + s <= j < b + rec_size(s, g) ==> #[trigger] reg_word(ext[j]) == x.regs[j - (b + SAVED + s)]
}

/// What the recursion frame at `i` of `st`, standing for the mark `sn[i]`,
/// says of the ext stack (VS-recurse-b). A call frame's record saved its
/// mark's state, keeps the `Recurse`'s return list, and names as its
/// parent the innermost open call below it; a return frame's record is
/// that of the innermost open call below it, the call it returned from.
pub(crate) open spec fn rec_frame_inv<U>(p: Program<U>, st: Seq<Frame>, sn: Seq<ChoiceC>, ext: Seq<usize>, i: int, s: nat, g: nat) -> bool {
    let a = aux_of(st[i]);
    let pc = pc_of(st[i]);
    let below = rec_open(p, sn.subrange(0, i), 0);
    &&& a + rec_size(s, g) <= ext.len()
    &&& sn[i] matches ChoiceC::Rec(x) && x.pc == pc as int
    &&& if calls(&p, pc) {
        &&& saved_ok(ext, a as int, sn[i]->Rec_0, s, g)
        &&& opt_spec(ext[a + PARENT]) == rec_of(st, below)
        &&& p.insts@[pc as int] matches Inst::Recurse { returns, .. } && opt_spec(ext[a + RETURNS]) == ret_word(returns)
    } else {
        &&& 0 <= below < i
        &&& aux_of(st[below]) == a
    }
}

/// The VM's recursion register and call records agree with the state
/// model's marks `sn` of the stack `st` (VS-recurse-b): the marks are the
/// recursion frames' (at their instructions), the register names the
/// record of the innermost open call ([`rec_open`]), and each recursion
/// frame says what [`rec_frame_inv`] says.
pub(crate) open spec fn rec_inv<U>(p: Program<U>, st: Seq<Frame>, sn: Seq<ChoiceC>, ext: Seq<usize>, rec: Option<usize>, s: nat, g: nat) -> bool {
    &&& sn.len() == st.len()
    &&& forall|i: int| 0 <= i < st.len() ==> (#[trigger] sn[i] is Rec) == is_rec(st[i])
    &&& rec == rec_of(st, rec_open(p, sn, 0))
    &&& forall|i: int| 0 <= i < st.len() && is_rec(#[trigger] st[i]) ==> rec_frame_inv(p, st, sn, ext, i, s, g)
}

/// A record reads the same in an ext stack that agrees with this one up
/// to its end.
proof fn lemma_saved_agree(ext: Seq<usize>, ext2: Seq<usize>, a: int, x: Config, s: nat, g: nat)
    requires
        saved_ok(ext, a, x, s, g),
        a + rec_size(s, g) <= ext2.len(),
        forall|j: int| 0 <= j < a + rec_size(s, g) ==> #[trigger] ext2[j] == ext[j],
    ensures
        saved_ok(ext2, a, x, s, g),
{
    assert forall|j: int| a + SAVED <= j < a + SAVED + s implies #[trigger] word_slot(ext2[j]) == x.slots[j - (a + SAVED)] by {
        assert(ext2[j] == ext[j]);
    }
    assert forall|j: int| a + SAVED + s <= j < a + rec_size(s, g) implies #[trigger] reg_word(ext2[j]) == x.regs[j - (a + SAVED + s)] by {
        assert(ext2[j] == ext[j]);
    }
}

/// [`rec_open`] goes the same way over two stacks whose marks are the same
/// kinds at the same places (`calls_c` alike).
proof fn lemma_rec_open_same<U>(p: Program<U>, a: Seq<ChoiceC>, b: Seq<ChoiceC>, d: nat)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i] is Rec) == (b[i] is Rec),
        forall|i: int| 0 <= i < a.len() && #[trigger] a[i] is Rec ==> calls_c(p, a[i]->Rec_0) == calls_c(p, b[i]->Rec_0),
    ensures
        rec_open(p, a, d) == rec_open(p, b, d),
    decreases a.len(),
{
    if a.len() > 0 {
        let a2 = a.drop_last();
        let b2 = b.drop_last();
        assert(a.last() == a[a.len() - 1]);
        assert(b.last() == b[b.len() - 1]);
        assert forall|i: int| 0 <= i < a2.len() implies (#[trigger] a2[i] is Rec) == (b2[i] is Rec) by {
            assert(a2[i] == a[i] && b2[i] == b[i]);
        }
        assert forall|i: int| 0 <= i < a2.len() && #[trigger] a2[i] is Rec implies calls_c(p, a2[i]->Rec_0) == calls_c(p, b2[i]->Rec_0) by {
            assert(a2[i] == a[i] && b2[i] == b[i]);
        }
        lemma_rec_open_same(p, a2, b2, d);
        lemma_rec_open_same(p, a2, b2, d + 1);
        if d > 0 {
            lemma_rec_open_same(p, a2, b2, (d - 1) as nat);
        }
    }
}

/// [`rec_open`] passes over marks that are not a recursion's: cutting
/// them off the top leaves it as it was.
proof fn lemma_rec_open_cut<U>(p: Program<U>, sn: Seq<ChoiceC>, k: int, d: nat)
    requires
        0 <= k <= sn.len(),
        forall|i: int| k <= i < sn.len() ==> !(#[trigger] sn[i] is Rec),
    ensures
        rec_open(p, sn, d) == rec_open(p, sn.subrange(0, k), d),
    decreases sn.len(),
{
    if sn.len() > k {
        let s2 = sn.drop_last();
        assert(sn.last() == sn[sn.len() - 1]);
        assert(!(sn.last() is Rec));
        assert forall|i: int| k <= i < s2.len() implies !(#[trigger] s2[i] is Rec) by {
            assert(s2[i] == sn[i]);
        }
        lemma_rec_open_cut(p, s2, k, d);
        assert(s2.subrange(0, k) =~= sn.subrange(0, k));
    } else {
        assert(sn.subrange(0, k) =~= sn);
    }
}

/// An empty stack, with no recursion open, keeps [`rec_inv`].
pub(crate) proof fn lemma_rec_inv_empty<U>(p: Program<U>, ext: Seq<usize>, s: nat, g: nat)
    ensures
        rec_inv(p, Seq::<Frame>::empty(), Seq::<ChoiceC>::empty(), ext, None, s, g),
{
}

/// Cutting the stack to its first `k` frames, none of those cut off a
/// recursion frame, keeps [`rec_inv`], and so does a wider ext stack that
/// agrees with it below the records.
pub(crate) proof fn lemma_rec_inv_cut<U>(
    p: Program<U>,
    st: Seq<Frame>,
    sn: Seq<ChoiceC>,
    ext: Seq<usize>,
    ext2: Seq<usize>,
    rec: Option<usize>,
    k: int,
    s: nat,
    g: nat,
)
    requires
        rec_inv(p, st, sn, ext, rec, s, g),
        0 <= k <= st.len(),
        forall|i: int| k <= i < st.len() ==> !is_rec(#[trigger] st[i]),
        agree(ext, ext2, ext.len() as int),
    ensures
        rec_inv(p, st.subrange(0, k), sn.subrange(0, k), ext2, rec, s, g),
{
    assert forall|i: int| k <= i < sn.len() implies !(#[trigger] sn[i] is Rec) by {
        assert(!is_rec(st[i]));
    }
    lemma_rec_open_cut(p, sn, k, 0);
    lemma_rec_inv_cut_bal(p, st, sn, ext, ext2, rec, k, s, g);
}

/// Cutting the stack to its first `k` frames keeps [`rec_inv`] when the
/// cut keeps the innermost open call ([`rec_open`]): a balanced segment,
/// every call in it returned and every return in it paired with a call
/// in it (VS-recurse-b, `levels::lemma_rec_open_bal`), whatever recursion
/// frames it holds. The register is kept, as an atomic group's or a
/// lookaround's end keeps it. A wider ext stack that agrees below the
/// records keeps it too.
pub(crate) proof fn lemma_rec_inv_cut_bal<U>(
    p: Program<U>,
    st: Seq<Frame>,
    sn: Seq<ChoiceC>,
    ext: Seq<usize>,
    ext2: Seq<usize>,
    rec: Option<usize>,
    k: int,
    s: nat,
    g: nat,
)
    requires
        rec_inv(p, st, sn, ext, rec, s, g),
        0 <= k <= st.len(),
        rec_open(p, sn.subrange(0, k), 0) == rec_open(p, sn, 0),
        agree(ext, ext2, ext.len() as int),
    ensures
        rec_inv(p, st.subrange(0, k), sn.subrange(0, k), ext2, rec, s, g),
{
    let st2 = st.subrange(0, k);
    let sn2 = sn.subrange(0, k);
    assert forall|i: int| 0 <= i < st2.len() implies (#[trigger] sn2[i] is Rec) == is_rec(st2[i]) by {
        assert(sn2[i] == sn[i] && st2[i] == st[i]);
    }
    let o = rec_open(p, sn, 0);
    lemma_rec_open(p, sn2, 0);
    assert(rec_of(st, o) == rec_of(st2, o)) by {
        if 0 <= o {
            assert(st2[o] == st[o]);
        }
    }
    assert forall|i: int| 0 <= i < st2.len() && is_rec(#[trigger] st2[i]) implies rec_frame_inv(p, st2, sn2, ext2, i, s, g) by {
        assert(st2[i] == st[i] && sn2[i] == sn[i]);
        assert(rec_frame_inv(p, st, sn, ext, i, s, g));
        assert(sn2.subrange(0, i) =~= sn.subrange(0, i));
        let b = rec_open(p, sn.subrange(0, i), 0);
        lemma_rec_open(p, sn.subrange(0, i), 0);
        if 0 <= b {
            assert(st2[b] == st[b]);
        }
        assert(rec_of(st2, b) == rec_of(st, b));
        let a = aux_of(st[i]) as int;
        assert forall|j: int| 0 <= j < a + rec_size(s, g) implies #[trigger] ext2[j] == ext[j] by {}
        if calls(&p, pc_of(st[i])) {
            lemma_saved_agree(ext, ext2, a, sn[i]->Rec_0, s, g);
            assert(ext2[a + PARENT] == ext[a + PARENT]);
            assert(ext2[a + RETURNS] == ext[a + RETURNS]);
        }
    }
}

/// Pushing a frame that is not a recursion's, standing for a mark that is
/// not a recursion's, keeps [`rec_inv`].
pub(crate) proof fn lemma_rec_inv_push<U>(
    p: Program<U>,
    st: Seq<Frame>,
    sn: Seq<ChoiceC>,
    ext: Seq<usize>,
    rec: Option<usize>,
    f: Frame,
    ch: ChoiceC,
    s: nat,
    g: nat,
)
    requires
        rec_inv(p, st, sn, ext, rec, s, g),
        !is_rec(f),
        !(ch is Rec),
    ensures
        rec_inv(p, st.push(f), sn.push(ch), ext, rec, s, g),
{
    let st2 = st.push(f);
    let sn2 = sn.push(ch);
    lemma_rec_open_cut(p, sn2, sn.len() as int, 0);
    assert(sn2.subrange(0, sn.len() as int) =~= sn);
    assert forall|i: int| 0 <= i < st2.len() implies (#[trigger] sn2[i] is Rec) == is_rec(st2[i]) by {
        if i < st.len() {
            assert(sn2[i] == sn[i] && st2[i] == st[i]);
        }
    }
    let o = rec_open(p, sn, 0);
    lemma_rec_open(p, sn, 0);
    if 0 <= o {
        assert(st2[o] == st[o]);
    }
    assert forall|i: int| 0 <= i < st2.len() && is_rec(#[trigger] st2[i]) implies rec_frame_inv(p, st2, sn2, ext, i, s, g) by {
        assert(i < st.len());
        assert(st2[i] == st[i] && sn2[i] == sn[i]);
        assert(rec_frame_inv(p, st, sn, ext, i, s, g));
        assert(sn2.subrange(0, i) =~= sn.subrange(0, i));
        let b = rec_open(p, sn.subrange(0, i), 0);
        lemma_rec_open(p, sn.subrange(0, i), 0);
        if 0 <= b {
            assert(st2[b] == st[b]);
        }
    }
}

/// Replacing the marks by ones of the same kinds at the same places, and
/// the same states at the call frames, keeps [`rec_inv`]: what a turn that
/// keeps the recursion frames' snapshots does.
pub(crate) proof fn lemma_rec_inv_marks<U>(
    p: Program<U>,
    st: Seq<Frame>,
    sn: Seq<ChoiceC>,
    sn2: Seq<ChoiceC>,
    ext: Seq<usize>,
    rec: Option<usize>,
    s: nat,
    g: nat,
)
    requires
        rec_inv(p, st, sn, ext, rec, s, g),
        sn2.len() == sn.len(),
        forall|i: int| 0 <= i < sn.len() && is_rec(#[trigger] st[i]) ==> sn2[i] == sn[i],
        forall|i: int| 0 <= i < sn.len() && !is_rec(#[trigger] st[i]) ==> !(sn2[i] is Rec),
    ensures
        rec_inv(p, st, sn2, ext, rec, s, g),
{
    assert forall|i: int| 0 <= i < st.len() implies (#[trigger] sn2[i] is Rec) == is_rec(st[i]) by {
        assert(sn[i] is Rec == is_rec(st[i]));
    }
    assert forall|k: int| 0 <= k <= sn.len() implies rec_open(p, sn.subrange(0, k), 0) == #[trigger] rec_open(p, sn2.subrange(0, k), 0) by {
        let a = sn.subrange(0, k);
        let b = sn2.subrange(0, k);
        assert forall|i: int| 0 <= i < a.len() implies (#[trigger] a[i] is Rec) == (b[i] is Rec) by {
            assert(a[i] == sn[i] && b[i] == sn2[i]);
            assert(sn[i] is Rec == is_rec(st[i]));
        }
        assert forall|i: int| 0 <= i < a.len() && #[trigger] a[i] is Rec implies calls_c(p, a[i]->Rec_0) == calls_c(p, b[i]->Rec_0) by {
            assert(a[i] == sn[i] && b[i] == sn2[i]);
            assert(sn[i] is Rec == is_rec(st[i]));
        }
        lemma_rec_open_same(p, a, b, 0);
    }
    assert(sn.subrange(0, sn.len() as int) =~= sn);
    assert(sn2.subrange(0, sn2.len() as int) =~= sn2);
    assert(rec_open(p, sn, 0) == rec_open(p, sn2, 0)) by {
        assert(rec_open(p, sn.subrange(0, sn.len() as int), 0) == rec_open(p, sn2.subrange(0, sn.len() as int), 0));
    }
    assert forall|i: int| 0 <= i < st.len() && is_rec(#[trigger] st[i]) implies rec_frame_inv(p, st, sn2, ext, i, s, g) by {
        assert(rec_frame_inv(p, st, sn, ext, i, s, g));
        assert(rec_open(p, sn.subrange(0, i), 0) == rec_open(p, sn2.subrange(0, i), 0));
    }
}

/// A call's frame pushed with its record at `base` on top of the ext
/// stack `e1` (VS-recurse-b): the record saved the caller's state `c`
/// (the call frame's mark), the `Recurse`'s return list and the innermost
/// recursion as its parent, and becomes the innermost recursion.
pub(crate) proof fn lemma_rec_inv_call<U>(
    p: Program<U>,
    st: Seq<Frame>,
    sn: Seq<ChoiceC>,
    e1: Seq<usize>,
    e2: Seq<usize>,
    rec: Option<usize>,
    f: Frame,
    c: Config,
    s: nat,
    g: nat,
)
    requires
        rec_inv(p, st, sn, e1, rec, s, g),
        is_rec(f),
        aux_of(f) == e1.len(),
        calls(&p, pc_of(f)),
        c.pc == pc_of(f) as int,
        agree(e1, e2, e1.len() as int),
        saved_ok(e2, e1.len() as int, c, s, g),
        opt_spec(e2[e1.len() + PARENT]) == rec,
        p.insts@[pc_of(f) as int] matches Inst::Recurse { returns, .. } && opt_spec(e2[e1.len() + RETURNS]) == ret_word(returns),
    ensures
        rec_inv(p, st.push(f), sn.push(ChoiceC::Rec(c)), e2, Some(e1.len() as usize), s, g),
{
    let n = st.len() as int;
    let st2 = st.push(f);
    let sn2 = sn.push(ChoiceC::Rec(c));
    assert(sn2.subrange(0, n) =~= sn);
    assert(calls_c(p, c));
    assert(sn2.last() == ChoiceC::Rec(c));
    assert(rec_open(p, sn2, 0) == n);
    lemma_rec_inv_cut(p, st, sn, e1, e2, rec, n, s, g);
    assert(st.subrange(0, n) =~= st);
    assert(sn.subrange(0, n) =~= sn);
    assert forall|i: int| 0 <= i < st2.len() implies (#[trigger] sn2[i] is Rec) == is_rec(st2[i]) by {
        if i < n {
            assert(sn2[i] == sn[i] && st2[i] == st[i]);
        }
    }
    let o = rec_open(p, sn, 0);
    lemma_rec_open(p, sn, 0);
    if 0 <= o {
        assert(st2[o] == st[o]);
    }
    assert forall|i: int| 0 <= i < st2.len() && is_rec(#[trigger] st2[i]) implies rec_frame_inv(p, st2, sn2, e2, i, s, g) by {
        if i < n {
            assert(st2[i] == st[i] && sn2[i] == sn[i]);
            assert(rec_frame_inv(p, st, sn, e2, i, s, g));
            assert(sn2.subrange(0, i) =~= sn.subrange(0, i));
            let b = rec_open(p, sn.subrange(0, i), 0);
            lemma_rec_open(p, sn.subrange(0, i), 0);
            if 0 <= b {
                assert(st2[b] == st[b]);
            }
        } else {
            assert(st2[i] == f && sn2[i] == ChoiceC::Rec(c));
            assert(sn2.subrange(0, i) =~= sn);
        }
    }
}

/// A return frame pushed for the innermost recursion, whose record is at
/// `base` (VS-recurse-b): the record's parent becomes the innermost
/// recursion ([`spec::lemma_rec_open_ret`]).
pub(crate) proof fn lemma_rec_inv_ret<U>(
    p: Program<U>,
    st: Seq<Frame>,
    sn: Seq<ChoiceC>,
    ext: Seq<usize>,
    base: usize,
    f: Frame,
    c: Config,
    s: nat,
    g: nat,
)
    requires
        rec_inv(p, st, sn, ext, Some(base), s, g),
        is_rec(f),
        aux_of(f) == base,
        !calls(&p, pc_of(f)),
        c.pc == pc_of(f) as int,
    ensures
        base + PARENT < ext.len(),
        rec_inv(p, st.push(f), sn.push(ChoiceC::Rec(c)), ext, opt_spec(ext[base + PARENT]), s, g),
{
    let n = st.len() as int;
    let st2 = st.push(f);
    let sn2 = sn.push(ChoiceC::Rec(c));
    let o = rec_open(p, sn, 0);
    lemma_rec_open(p, sn, 0);
    assert(0 <= o < n);
    assert(is_rec(st[o]));
    assert(rec_frame_inv(p, st, sn, ext, o, s, g));
    assert(calls(&p, pc_of(st[o])));
    assert(sn2.subrange(0, n) =~= sn);
    assert(!calls_c(p, c));
    assert(sn2.last() == ChoiceC::Rec(c));
    assert(rec_open(p, sn2, 0) == rec_open(p, sn, 1));
    spec_lemma_rec_open_ret(p, sn);
    let b = rec_open(p, sn.subrange(0, o), 0);
    lemma_rec_open(p, sn.subrange(0, o), 0);
    if 0 <= b {
        assert(st2[b] == st[b]);
    }
    assert forall|i: int| 0 <= i < st2.len() implies (#[trigger] sn2[i] is Rec) == is_rec(st2[i]) by {
        if i < n {
            assert(sn2[i] == sn[i] && st2[i] == st[i]);
        }
    }
    assert forall|i: int| 0 <= i < st2.len() && is_rec(#[trigger] st2[i]) implies rec_frame_inv(p, st2, sn2, ext, i, s, g) by {
        if i < n {
            assert(st2[i] == st[i] && sn2[i] == sn[i]);
            assert(rec_frame_inv(p, st, sn, ext, i, s, g));
            assert(sn2.subrange(0, i) =~= sn.subrange(0, i));
            let b2 = rec_open(p, sn.subrange(0, i), 0);
            lemma_rec_open(p, sn.subrange(0, i), 0);
            if 0 <= b2 {
                assert(st2[b2] == st[b2]);
            }
        } else {
            assert(st2[i] == f && sn2[i] == ChoiceC::Rec(c));
            assert(sn2.subrange(0, i) =~= sn);
            assert(st2[o] == st[o]);
        }
    }
}

/// [`spec::lemma_rec_open_ret`] with one return to match.
proof fn spec_lemma_rec_open_ret<U>(p: Program<U>, sn: Seq<ChoiceC>)
    requires
        rec_open(p, sn, 0) >= 0,
    ensures
        rec_open(p, sn, 1) == rec_open(p, sn.subrange(0, rec_open(p, sn, 0)), 0),
{
    lemma_rec_open_ret(p, sn, 0);
}

/// Popping a call frame, the top one (VS-recurse-b): its record's parent
/// becomes the innermost recursion, and the ext stack may be cut to its
/// record, which lies above every other frame's.
pub(crate) proof fn lemma_rec_inv_pop_call<U>(
    p: Program<U>,
    st: Seq<Frame>,
    sn: Seq<ChoiceC>,
    ext: Seq<usize>,
    ext2: Seq<usize>,
    rec: Option<usize>,
    s: nat,
    g: nat,
)
    requires
        rec_inv(p, st, sn, ext, rec, s, g),
        st.len() > 0,
        is_rec(st.last()),
        calls(&p, pc_of(st.last())),
        forall|i: int| 0 <= i < st.len() - 1 && is_rec(#[trigger] st[i]) ==> aux_of(st[i]) + rec_size(s, g) <= aux_of(st.last()),
        agree(ext, ext2, aux_of(st.last()) as int),
    ensures
        aux_of(st.last()) + PARENT < ext.len(),
        rec_inv(p, st.drop_last(), sn.drop_last(), ext2, opt_spec(ext[aux_of(st.last()) + PARENT]), s, g),
{
    let n = st.len() - 1;
    let top = aux_of(st.last()) as int;
    let st2 = st.drop_last();
    let sn2 = sn.drop_last();
    assert(st.last() == st[n]);
    assert(rec_frame_inv(p, st, sn, ext, n, s, g));
    assert(sn.subrange(0, n) =~= sn2);
    assert(st.subrange(0, n) =~= st2);
    let b = rec_open(p, sn2, 0);
    lemma_rec_open(p, sn2, 0);
    if 0 <= b {
        assert(st2[b] == st[b]);
    }
    assert forall|i: int| 0 <= i < st2.len() implies (#[trigger] sn2[i] is Rec) == is_rec(st2[i]) by {
        assert(sn2[i] == sn[i] && st2[i] == st[i]);
    }
    assert forall|i: int| 0 <= i < st2.len() && is_rec(#[trigger] st2[i]) implies rec_frame_inv(p, st2, sn2, ext2, i, s, g) by {
        assert(st2[i] == st[i] && sn2[i] == sn[i]);
        assert(rec_frame_inv(p, st, sn, ext, i, s, g));
        assert(sn2.subrange(0, i) =~= sn.subrange(0, i));
        let b2 = rec_open(p, sn.subrange(0, i), 0);
        lemma_rec_open(p, sn.subrange(0, i), 0);
        if 0 <= b2 {
            assert(st2[b2] == st[b2]);
        }
        let a = aux_of(st[i]) as int;
        assert(a + rec_size(s, g) <= top);
        assert forall|j: int| 0 <= j < a + rec_size(s, g) implies #[trigger] ext2[j] == ext[j] by {}
        if calls(&p, pc_of(st[i])) {
            lemma_saved_agree(ext, ext2, a, sn[i]->Rec_0, s, g);
            assert(ext2[a + PARENT] == ext[a + PARENT]);
            assert(ext2[a + RETURNS] == ext[a + RETURNS]);
        }
    }
}

/// Popping a return frame, the top one (VS-recurse-b): the call it
/// returned from, whose record it names, is the innermost recursion again.
pub(crate) proof fn lemma_rec_inv_pop_ret<U>(
    p: Program<U>,
    st: Seq<Frame>,
    sn: Seq<ChoiceC>,
    ext: Seq<usize>,
    rec: Option<usize>,
    s: nat,
    g: nat,
)
    requires
        rec_inv(p, st, sn, ext, rec, s, g),
        st.len() > 0,
        is_rec(st.last()),
        !calls(&p, pc_of(st.last())),
    ensures
        rec_inv(p, st.drop_last(), sn.drop_last(), ext, Some(aux_of(st.last())), s, g),
{
    let n = st.len() - 1;
    let st2 = st.drop_last();
    let sn2 = sn.drop_last();
    assert(st.last() == st[n]);
    assert(rec_frame_inv(p, st, sn, ext, n, s, g));
    assert(sn.subrange(0, n) =~= sn2);
    let b = rec_open(p, sn2, 0);
    assert(st2[b] == st[b]);
    assert forall|i: int| 0 <= i < st2.len() implies (#[trigger] sn2[i] is Rec) == is_rec(st2[i]) by {
        assert(sn2[i] == sn[i] && st2[i] == st[i]);
    }
    assert forall|i: int| 0 <= i < st2.len() && is_rec(#[trigger] st2[i]) implies rec_frame_inv(p, st2, sn2, ext, i, s, g) by {
        assert(st2[i] == st[i] && sn2[i] == sn[i]);
        assert(rec_frame_inv(p, st, sn, ext, i, s, g));
        assert(sn2.subrange(0, i) =~= sn.subrange(0, i));
        let b2 = rec_open(p, sn.subrange(0, i), 0);
        lemma_rec_open(p, sn.subrange(0, i), 0);
        if 0 <= b2 {
            assert(st2[b2] == st[b2]);
        }
    }
}

/// What [`rec_inv`] says of the innermost recursion, whose record is at
/// `base` (VS-recurse-b): it is the call frame at [`rec_open`], whose
/// mark's state the record saved, with the `Recurse`'s return list.
pub(crate) proof fn lemma_rec_inv_open<U>(
    p: Program<U>,
    st: Seq<Frame>,
    sn: Seq<ChoiceC>,
    ext: Seq<usize>,
    base: usize,
    s: nat,
    g: nat,
)
    requires
        rec_inv(p, st, sn, ext, Some(base), s, g),
    ensures
        ({
            let o = rec_open(p, sn, 0);
            &&& 0 <= o < st.len()
            &&& is_rec(st[o]) && aux_of(st[o]) == base && calls(&p, pc_of(st[o]))
            &&& sn[o] matches ChoiceC::Rec(x) && x.pc == pc_of(st[o]) as int && saved_ok(ext, base as int, x, s, g)
            &&& p.insts@[pc_of(st[o]) as int] matches Inst::Recurse { returns, .. } && opt_spec(ext[base + RETURNS]) == ret_word(returns)
        }),
{
    let o = rec_open(p, sn, 0);
    lemma_rec_open(p, sn, 0);
    assert(rec_frame_inv(p, st, sn, ext, o, s, g));
}

/// What the innermost recursion's record says, on a typed ext stack
/// ([`ext_ok`]) that [`rec_inv`] ties to the marks `sn` (VS-recurse-b): it
/// is the record of the call at [`rec_open`], it saved that mark's state,
/// returns after its `Recurse`, into that `Recurse`'s group, with its
/// return list.
pub(crate) proof fn lemma_rec_open_record<U>(
    p: &Program<U>,
    ext: Seq<usize>,
    st: Seq<Frame>,
    sn: Seq<ChoiceC>,
    base: usize,
    s: nat,
    g: nat,
    t: Seq<bool>,
    n: int,
)
    requires
        ext_ok(p, ext, st, Some(base), s, g, t, n),
        rec_inv(*p, st, sn, ext, Some(base), s, g),
    ensures
        ({
            let o = rec_open(*p, sn, 0);
            &&& 0 <= o < st.len()
            &&& sn[o] matches ChoiceC::Rec(x) && x.pc == pc_of(st[o]) as int && calls_c(*p, x) && saved_ok(ext, base as int, x, s, g)
                && ext[base + RETURN_PC] == x.pc + 1 && (p.insts@[x.pc] matches Inst::Recurse { group, returns, .. } && ext[base
                + GROUP] as int == group as int && opt_spec(ext[base + RETURNS]) == ret_word(returns))
            &&& base + rec_size(s, g) <= ext.len()
        }),
{
    let o = rec_open(*p, sn, 0);
    lemma_rec_inv_open(*p, st, sn, ext, base, s, g);
    assert(is_rec(st[o]));
    assert(rec_frame_ok(p, ext, st.subrange(0, o), pc_of(st[o]), aux_of(st[o]), s, g, t, n));
    lemma_parent(p, ext, base, s, g, t, n);
}

/// A call frame's record lies above every recursion frame's below it
/// ([`rec_frame_ok`]): what popping it ([`lemma_rec_inv_pop_call`]) needs.
pub(crate) proof fn lemma_call_below<U>(
    p: &Program<U>,
    ext: Seq<usize>,
    stack: Seq<Frame>,
    pc: u32,
    aux: usize,
    s: nat,
    g: nat,
    t: Seq<bool>,
    n: int,
)
    requires
        rec_frame_ok(p, ext, stack, pc, aux, s, g, t, n),
        calls(p, pc),
    ensures
        forall|i: int| 0 <= i < stack.len() && is_rec(#[trigger] stack[i]) ==> aux_of(stack[i]) + rec_size(s, g) <= aux,
{
}

/// With no recursion's mark on the stack, the recursion register of
/// [`rec_inv`] is none, and [`rec_open`] finds no call.
pub(crate) proof fn lemma_rec_inv_no_rec<U>(
    p: Program<U>,
    st: Seq<Frame>,
    sn: Seq<ChoiceC>,
    ext: Seq<usize>,
    rec: Option<usize>,
    s: nat,
    g: nat,
)
    requires
        sn.len() == st.len(),
        forall|i: int| 0 <= i < st.len() ==> !(#[trigger] sn[i] is Rec) && !is_rec(st[i]),
    ensures
        rec_inv(p, st, sn, ext, rec, s, g) <==> rec is None,
{
    lemma_rec_open_cut(p, sn, 0, 0);
    assert(sn.subrange(0, 0) =~= Seq::<ChoiceC>::empty());
}

// ---- what a call and a return charge (VS8, VS-recurse-b) ----

/// A step's worth of memory (VS8): a frame and two trail entries.
pub(crate) open spec fn unit_bytes() -> int {
    (spec_size_of::<Frame>() + 2 * spec_size_of::<Undo>()) as int
}

/// A limit error `e` from an operation at `m` that needs `x` bytes more
/// (VS8): the match calls had reached the limit, a frame more passes the
/// depth limit, or the memory with `x` bytes more reaches the heap limit.
pub(crate) open spec fn hit_with<'a, 's, U: CodeUnit>(m: &Machine<'a, 's, U>, e: i32, x: int) -> bool {
    &&& e == codes::ERROR_MATCHLIMIT ==> m.budget.spec_match_calls() >= m.budget.spec_match_limit()
    &&& e == codes::ERROR_DEPTHLIMIT ==> m.state.stack@.len() + 1 > m.budget.spec_depth_limit()
    &&& e == codes::ERROR_HEAPLIMIT && m.budget.spec_heap_limit_bytes() < usize::MAX ==> heap_reached(
        m.budget.spec_heap_limit_bytes() as int,
        m.core_need() + x,
    )
}

/// A word, of a record or of the innermost table, is at most 8 bytes, and
/// `k` steps' worth of memory holds a frame and `32 * k` bytes (VS8): a
/// trail entry is 16 to 32 bytes on either pointer width (`stack.rs`'s
/// layout directives).
pub(crate) proof fn lemma_unit_room(k: int)
    requires
        k >= 1,
    ensures
        spec_size_of::<usize>() <= 8,
        unit_bytes() * k >= spec_size_of::<Frame>() + 32 * k,
        unit_bytes() * ((k - 1) + 1) >= spec_size_of::<Frame>() + 32 * k,
        spec_size_of::<Frame>() >= 0,
        16 <= spec_size_of::<Undo>() <= 32,
{
    broadcast use vstd::layout::layout_of_primitives;

    assert((k - 1) + 1 == k);

    assert(spec_size_of::<usize>() * 8 == usize::BITS);
    let f = spec_size_of::<Frame>() as int;
    super::stack::lemma_undo_size();
    let w = unit_bytes();
    assert(w * k >= f + 32 * k) by (nonlinear_arith)
        requires
            f >= 0,
            k >= 1,
            w >= f + 32,
    ;
}

/// A limit error at `m`, which stands within `n + 1` steps' worth of
/// memory, `n` match calls and `n` frames of `a` with `x` bytes more, is
/// one `n` steps from `a` account for ([`Machine::over`], VS8).
pub(crate) proof fn lemma_hit_over<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, m: &Machine<'a, 's, U>, x: int, n: int)
    requires
        0 <= n,
        m.budget.same_limits(a.budget),
        m.budget.spec_match_calls() <= a.budget.spec_match_calls() + n,
        m.state.stack@.len() <= a.state.stack@.len() + n,
        m.core_need() + x <= a.core_need() + unit_bytes() * (n + 1),
    ensures
        forall|e: i32| hit_with(m, e, x) ==> #[trigger] a.over(e, n),
{
}

/// The ext stack's length.
pub(crate) open spec fn ext_len<'a, 's, U: CodeUnit>(m: &Machine<'a, 's, U>) -> int {
    m.state.ext@.len() as int
}

/// The innermost table's length.
pub(crate) open spec fn inn_len<'a, 's, U: CodeUnit>(m: &Machine<'a, 's, U>) -> int {
    m.state.innermost@.len() as int
}

/// The trail's length.
pub(crate) open spec fn trail_len<'a, 's, U: CodeUnit>(m: &Machine<'a, 's, U>) -> int {
    m.state.trail@.len() as int
}

/// The room [`Machine::reserve_ext`] made and charged for a call record
/// that ends at `end` (#1876): the ext stack holds the words up to `end`
/// without growing, and, if the heap bound held at the call, the words
/// still to come fit.
pub(crate) closed spec fn room_left<'a, 's, U: CodeUnit>(m0: &Machine<'a, 's, U>, m: &Machine<'a, 's, U>, end: int) -> bool {
    &&& m.state.ext@.len() <= end <= budget::spec_capacity(&m.state.ext)
    &&& (m0.heap_ok() ==> m.fits((end - m.state.ext@.len()) * spec_size_of::<usize>()))
}

/// A record's reservation of `words` makes [`room_left`] for them, and a
/// refusal of it is one the call's cost accounts for (VS8).
pub(crate) proof fn lemma_room_reserved<'a, 's, U: CodeUnit>(m0: &Machine<'a, 's, U>, m: &Machine<'a, 's, U>, words: int)
    requires
        words >= 0,
        m.state.ext@.len() + words <= budget::spec_capacity(&m.state.ext),
        m0.heap_ok() ==> m.fits(words * spec_size_of::<usize>()),
    ensures
        room_left(m0, m, ext_len(m) + words),
{
    reveal(room_left);
}

/// The words `words` of a record need are within the call's cost
/// (VS8): a refusal to reserve them is a limit error the call accounts
/// for.
pub(crate) proof fn lemma_reserve_hit<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, m: &Machine<'a, 's, U>, words: int, n: int)
    requires
        0 <= n,
        words >= 0,
        spec_size_of::<usize>() <= 8,
        m.budget.same_limits(a.budget),
        m.budget.spec_match_calls() <= a.budget.spec_match_calls() + n,
        m.state.stack@.len() <= a.state.stack@.len() + n,
        m.core_need() + 8 * words <= a.core_need() + unit_bytes() * (n + 1),
    ensures
        forall|e: i32| hit_with(m, e, words * spec_size_of::<usize>()) ==> #[trigger] a.over(e, n),
{
    let z = spec_size_of::<usize>() as int;
    assert(words * z <= 8 * words) by (nonlinear_arith)
        requires
            0 <= z <= 8,
            words >= 0,
    ;
    lemma_hit_over(a, m, words * z, n);
}

/// Before a record word goes on: there is room for it.
pub(crate) proof fn lemma_room_before<'a, 's, U: CodeUnit>(m0: &Machine<'a, 's, U>, m: &Machine<'a, 's, U>, end: int)
    requires
        room_left(m0, m, end),
        m.state.ext@.len() < end,
    ensures
        ext_len(m) < ext_cap(m),
{
    reveal(room_left);
}

/// The ext stack's capacity.
pub(crate) open spec fn ext_cap<'a, 's, U: CodeUnit>(m: &Machine<'a, 's, U>) -> int {
    budget::spec_capacity(&m.state.ext) as int
}

/// A record word pushed into the room (#1876): one word less is left,
/// and the heap bound holds.
pub(crate) proof fn lemma_room_push<'a, 's, U: CodeUnit>(m0: &Machine<'a, 's, U>, a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, end: int)
    requires
        room_left(m0, a, end),
        a.state.ext@.len() < end,
        b.state.ext@.len() == a.state.ext@.len() + 1,
        budget::spec_capacity(&b.state.ext) == budget::spec_capacity(&a.state.ext),
        b.state.spec_heap_need() == a.state.spec_heap_need() + spec_size_of::<usize>(),
        b.heap_slack == a.heap_slack,
        *b.budget == *a.budget,
    ensures
        room_left(m0, b, end),
        m0.heap_ok() ==> b.heap_ok(),
{
    reveal(room_left);
    let z = spec_size_of::<usize>() as int;
    let rem = end - a.state.ext@.len();
    assert((rem - 1) * z >= 0) by (nonlinear_arith)
        requires
            rem >= 1,
            z >= 0,
    ;
}

/// The memory a heap check counts moves only with the ext stack and the
/// innermost table, when the other vectors keep their lengths.
pub(crate) proof fn lemma_core_words<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>)
    requires
        b.state.stack@.len() == a.state.stack@.len(),
        b.state.trail@.len() == a.state.trail@.len(),
        b.state.slots@.len() == a.state.slots@.len(),
        b.state.regs@.len() == a.state.regs@.len(),
    ensures
        b.core_need() == a.core_need() + (ext_len(b) - ext_len(a)) * spec_size_of::<usize>() + (inn_len(b) - inn_len(a))
            * spec_size_of::<usize>(),
        ext_len(b) >= ext_len(a) && inn_len(b) >= inn_len(a) ==> b.core_need() <= a.core_need() + 8 * (ext_len(b)
            - ext_len(a)) + 8 * (inn_len(b) - inn_len(a)),
        ext_len(b) <= ext_len(a) && inn_len(b) == inn_len(a) ==> b.core_need() <= a.core_need(),
{
    lemma_unit_room(1);
    reveal(super::exec::elem_bytes);
    let z = spec_size_of::<usize>() as int;
    let (x1, x2, y1, y2) = (
        a.state.ext@.len() as int,
        b.state.ext@.len() as int,
        a.state.innermost@.len() as int,
        b.state.innermost@.len() as int,
    );
    assert(x2 * z == x1 * z + (x2 - x1) * z) by (nonlinear_arith);
    assert(y2 * z == y1 * z + (y2 - y1) * z) by (nonlinear_arith);
    if x2 >= x1 {
        assert((x2 - x1) * z <= 8 * (x2 - x1)) by (nonlinear_arith)
            requires
                x2 >= x1,
                0 <= z <= 8,
        ;
    } else {
        assert((x2 - x1) * z <= 0) by (nonlinear_arith)
            requires
                x2 < x1,
                0 <= z,
        ;
    }
    if y2 >= y1 {
        assert((y2 - y1) * z <= 8 * (y2 - y1)) by (nonlinear_arith)
            requires
                y2 >= y1,
                0 <= z <= 8,
        ;
    }
}

/// [`lemma_core_words`] with the trail growing too: a trail entry is at
/// most 32 bytes, and the words that moved count at most 8 bytes each.
pub(crate) proof fn lemma_core_trail<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>)
    requires
        b.state.stack@.len() == a.state.stack@.len(),
        b.state.slots@.len() == a.state.slots@.len(),
        b.state.regs@.len() == a.state.regs@.len(),
        b.state.innermost@.len() == a.state.innermost@.len(),
        b.state.ext@.len() >= a.state.ext@.len(),
    ensures
        trail_len(b) >= trail_len(a) ==> b.core_need() <= a.core_need() + (trail_len(b) - trail_len(a)) * 32 + 8 * (
        ext_len(b) - ext_len(a)),
        ext_len(b) == ext_len(a) ==> b.core_need() == a.core_need() + (trail_len(b) - trail_len(a)) * spec_size_of::<
            Undo,
        >(),
        ext_len(b) == ext_len(a) && trail_len(b) >= trail_len(a) ==> b.core_need() <= a.core_need() + (trail_len(b)
            - trail_len(a)) * 32,
        // One trail entry more at `b`, charged at most 32 bytes an entry.
        b.core_need() + spec_size_of::<Undo>() <= a.core_need() + 32 * (if trail_len(b) + 1 >= trail_len(a) {
            trail_len(b) + 1 - trail_len(a)
        } else {
            0
        }) + 8 * (ext_len(b) - ext_len(a)),
{
    reveal(super::exec::elem_bytes);
    lemma_unit_room(1);
    let z = spec_size_of::<usize>() as int;
    let (x1, x2, t1, t2) = (
        a.state.ext@.len() as int,
        b.state.ext@.len() as int,
        a.state.trail@.len() as int,
        b.state.trail@.len() as int,
    );
    assert(x2 * z == x1 * z + (x2 - x1) * z) by (nonlinear_arith);
    assert((x2 - x1) * z <= 8 * (x2 - x1)) by (nonlinear_arith)
        requires
            x2 >= x1,
            0 <= z <= 8,
    ;
    let u = spec_size_of::<Undo>() as int;
    assert(t2 * u == t1 * u + (t2 - t1) * u) by (nonlinear_arith);
    if t2 >= t1 {
        assert((t2 - t1) * u <= (t2 - t1) * 32) by (nonlinear_arith)
            requires
                t2 >= t1,
                u <= 32,
        ;
    }
    let d = t2 + 1 - t1;
    assert(d * u == (t2 - t1) * u + u) by (nonlinear_arith)
        requires
            d == t2 + 1 - t1,
    ;
    if d >= 0 {
        assert(d * u <= d * 32) by (nonlinear_arith)
            requires
                d >= 0,
                u <= 32,
        ;
    } else {
        assert(d * u <= 0) by (nonlinear_arith)
            requires
                d < 0,
                u >= 0,
        ;
    }
}

/// A limit error at `m`, which holds `a`'s match calls and frames and at
/// most `y - x` bytes more memory, with `x` bytes more, is one `a` meets
/// with `y` bytes more.
pub(crate) proof fn lemma_hit_mono<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, m: &Machine<'a, 's, U>, x: int, y: int)
    requires
        *m.budget == *a.budget,
        m.state.stack@.len() == a.state.stack@.len(),
        m.core_need() + x <= a.core_need() + y,
    ensures
        forall|e: i32| hit_with(m, e, x) ==> #[trigger] hit_with(a, e, y),
{
}

/// A machine with the same stack, trail and state keeps the snapshots.
pub(crate) proof fn lemma_snaps_same<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>)
    requires
        b.state.stack@ == a.state.stack@,
        b.state.trail@ == a.state.trail@,
        b.state.slots@ == a.state.slots@,
        b.state.regs@ == a.state.regs@,
        b.state.start == a.state.start,
        b.state.mark == a.state.mark,
    ensures
        b.snaps_kept(a),
{
    reveal(Machine::snaps_kept);
    assert(b.config().slots =~= a.config().slots);
    assert(b.config().regs =~= a.config().regs);
    super::spec::lemma_snaps_state(a.state.stack@, a.state.trail@, b.config(), a.config());
}

/// The return list a record's `RETURNS` word names: none is the empty
/// list, as is one past the program's (which `restore` refuses).
pub(crate) open spec fn rec_list<U>(p: Program<U>, w: Option<usize>) -> Seq<u32> {
    match w {
        Some(l) => if l < p.lists@.len() {
            p.lists@[l as int]@
        } else {
            Seq::empty()
        },
        None => Seq::empty(),
    }
}

/// The slots the record at `b` saved, as the state model sees them.
pub(crate) open spec fn saved_slots_of(ext: Seq<usize>, b: int, s: nat) -> Seq<Option<int>> {
    Seq::new(s, |j: int| word_slot(ext[b + SAVED + j]))
}

/// The registers the record at `b` saved, as the state model sees them.
pub(crate) open spec fn saved_regs_of(ext: Seq<usize>, b: int, s: nat, g: nat) -> Seq<int> {
    Seq::new(g, |j: int| ext[b + SAVED + s + j] as int)
}

/// The memory `restore` may add on the way, with `s` slots, `g`
/// registers and a return list of `l` groups: a trail entry for the
/// no-op write, each slot, each register and each returned slot, and a
/// word for each slot it parks.
pub(crate) open spec fn restore_bytes(s: int, g: int, l: int) -> int {
    32 * (1 + s + g + 2 * l) + 16 * l
}

/// The word `restore` parked for slot `j2` of the `k2`th group of `list`
/// is that slot's value in `slots`.
pub(crate) open spec fn parked_ok(ext: Seq<usize>, at: int, slots: Seq<Option<usize>>, list: Seq<u32>, k2: int, j2: int) -> bool {
    &&& 2 * list[k2] + j2 < slots.len()
    &&& opt_spec(ext[at + 2 * k2 + j2]) == slots[2 * list[k2] + j2]
}

/// Slot `q` is one of the first `k` groups' of `list`, or one of the
/// first `j` slots of the `k`th group's: those `restore` has put back.
pub(crate) open spec fn put_back(list: Seq<u32>, k: int, j: int, q: int) -> bool {
    in_list(list.subrange(0, k), q / 2) || (k < list.len() && q / 2 == list[k] as int && q % 2 < j)
}

/// The slots `restore` holds once it has put back what [`put_back`]
/// names: those values from `cur`, the record's elsewhere.
pub(crate) open spec fn back_slots(saved: Seq<Option<int>>, cur: Seq<Option<int>>, list: Seq<u32>, k: int, j: int) -> Seq<Option<int>> {
    Seq::new(cur.len(), |q: int| if put_back(list, k, j, q) { cur[q] } else { saved[q] })
}

/// What `restore` does from `a` for the record at `base`, ending as `b`
/// with `r` (VS-recurse-b): the slots the record saved but the return
/// list's groups', whose values are kept ([`ret_slots`]), and the
/// registers it saved, every write on the trail (the snapshots kept),
/// within [`restore_bytes`] of memory; a limit error is the heap's,
/// within those bytes.
#[verifier::opaque]
pub(crate) open spec fn restored<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<(), i32>, base: usize, list: Seq<u32>) -> bool {
    let s = a.state.slots@.len();
    let g = a.state.regs@.len();
    &&& r matches Err(e) ==> (limit_code(e) ==> hit_with(a, e, restore_bytes(s as int, g as int, list.len() as int)))
    &&& r is Ok ==> {
        &&& b.snaps_kept(a)
        &&& b.state.slots@.len() == s
        &&& b.state.regs@.len() == g
        &&& b.config().slots == ret_slots(saved_slots_of(a.state.ext@, base as int, s), a.config().slots, list)
        &&& b.config().regs == saved_regs_of(a.state.ext@, base as int, s, g)
        &&& b.state.start == a.state.start
        &&& b.state.mark == a.state.mark
        &&& b.state.stack@ == a.state.stack@
        &&& b.state.ext@ == a.state.ext@
        &&& b.state.recursion == a.state.recursion
        &&& b.state.innermost@ == a.state.innermost@
        &&& *b.budget == *a.budget
        &&& b.pushed == a.pushed
        &&& b.state.trail@.len() <= a.state.trail@.len() + 1 + s + g + 2 * list.len()
        &&& b.core_need() <= a.core_need() + 32 * (1 + s + g + 2 * list.len())
        &&& super::assert::group_kept(a, b)
        &&& b.pc == a.pc
        &&& b.pos == a.pos
    }
}

/// What `call` does from `a`, ending as `b` with `r` (VS-recurse-b): it
/// pushes the call's frame, at the `Recurse` and its position, marked with
/// the trail's length, whose `aux` is the record it writes on top of the
/// ext stack; the record saved `a`'s slots and registers, the `Recurse`'s
/// return list and the innermost recursion as its parent, and becomes the
/// innermost recursion. It goes on at the target with the state kept,
/// within the call's cost in fuel ([`call_cost`]); a limit error is one
/// fewer steps account for. Opaque, so that `run`'s other turns do not
/// unfold it ([`called_ok`]).
pub(crate) open spec fn called<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    r: Result<Step, i32>,
    group: u32,
    target: usize,
    returns: Option<u32>,
) -> bool {
    &&& r matches Err(e) ==> (limit_code(e) ==> a.over(e, call_cost(a.config(), group) - 1))
    &&& r is Ok ==> r == Ok::<Step, i32>(Step::Goto(target)) && called_ok(a, b, group, returns)
}

/// [`called`] for a call that went on (VS-recurse-b).
#[verifier::opaque]
pub(crate) open spec fn called_ok<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    group: u32,
    returns: Option<u32>,
) -> bool {
    let base = a.state.ext@.len();
    let k = call_cost(a.config(), group);
    {
        &&& a.pc <= u32::MAX
        &&& b.state.stack@ == a.state.stack@.push(
            Frame::Group {
                kind: GroupKind::Recurse,
                pc: a.pc as u32,
                pos: a.pos,
                trail: a.state.trail@.len() as usize,
                aux: base as usize,
            },
        )
        &&& b.state.trail@ == a.state.trail@
        &&& b.state.slots@ == a.state.slots@
        &&& b.state.regs@ == a.state.regs@
        &&& b.state.start == a.state.start
        &&& b.state.mark == a.state.mark
        &&& b.pc == a.pc
        &&& b.pos == a.pos
        &&& super::assert::group_kept(a, b)
        &&& agree(a.state.ext@, b.state.ext@, base as int)
        &&& saved_ok(b.state.ext@, base as int, a.config(), a.state.slots@.len(), a.state.regs@.len())
        &&& opt_spec(b.state.ext@[base + PARENT]) == a.state.recursion
        &&& opt_spec(b.state.ext@[base + RETURNS]) == ret_word(returns)
        &&& b.state.recursion == Some(base as usize)
        &&& b.pushed == 1
        &&& b.within(a, k as int)
    }
}

/// [`lemma_cond_r_reads`]'s answer: the program has a recursion's
/// instruction, the recursion register is set where [`rec_open`] finds a
/// call, and the innermost record's group word is [`rec_group_c`].
pub(crate) open spec fn cond_r_reads<U: CodeUnit>(m: &Machine<'_, '_, U>) -> bool {
    &&& !super::spec::no_recurse(*m.prog)
    &&& (m.state.recursion is Some) == (rec_open(*m.prog, snaps_of(m), 0) >= 0)
    &&& rec_group_word(m.state) == rec_group_c(*m.prog, snaps_of(m))
}

/// What a recursion condition reads agrees with the state model's
/// innermost open call (VS-cond-R): on a machine whose records agree with
/// its snapshots ([`cond_r_pre`]), the recursion register is set exactly
/// where [`rec_open`] finds a call, and the innermost record's group word
/// is that call's group ([`rec_group_c`], `lemma_rec_open_record`).
proof fn lemma_cond_r_reads<U: CodeUnit>(m: &Machine<'_, '_, U>)
    requires
        cond_r_pre(m),
    ensures
        cond_r_reads(m),
{
    reveal(cond_r_pre);
    let p = *m.prog;
    let st = m.state.stack@;
    let sn = snaps_of(m);
    let s = m.state.slots@.len();
    let g = m.state.regs@.len();
    assert(rec_inv(p, st, sn, m.state.ext@, m.state.recursion, s, g));
    lemma_rec_open(p, sn, 0);
    let o = rec_open(p, sn, 0);
    match m.state.recursion {
        Some(base) => {
            lemma_rec_open_record(m.prog, m.state.ext@, st, sn, base, s, g, m.pos_regs@, m.whole@.len() as int);
            assert(base + GROUP < m.state.ext@.len());
        },
        None => {
            assert(o == -1);
        },
    }
}

/// Runs a recursion or conditional instruction.
pub(crate) fn step<U: CodeUnit>(m: &mut Machine<'_, '_, U>, inst: Inst) -> (r: Result<Step, i32>)
    requires
        old(m).window(),
        old(m).covered() ==> !excluded(inst),
        rec_inst(inst) ==> old(m).ext_ok() && (old(m).pc as int) < old(m).prog.insts@.len()
            && old(m).prog.insts@[old(m).pc as int] == inst,
    ensures
        r is Ok ==> final(m).step_from(old(m)),
        r is Ok ==> inst is Recurse || inst is GroupEnd || inst is Cond,
        r matches Ok(Step::Goto(t)) ==> (inst matches Inst::GroupEnd { group } ==> returns_after(old(m).prog, t as int, group)),
        r matches Ok(s) ==> (inst matches Inst::Cond { no, .. } ==> final(m).pos == old(m).pos && final(m).pc == old(m).pc && final(m).state.stack@ == old(m).state.stack@ && final(m).state.open_look == old(m).state.open_look && (s is Next || (s matches Step::Goto(t) && t == no as usize))),
        // VS-cond: a condition on the capture state steps as the state
        // model's `cond_next_c` says, and charges nothing.
        // VS-cond-R: so does a recursion condition on a machine whose
        // records agree with its snapshots (`cond_stepped` reads that),
        // and no condition's error is a limit's.
        inst is Cond ==> old(m).cond_stepped(final(m), r, inst) && final(m).quiet(old(m), r),
        inst is Cond ==> (r matches Err(e) ==> !limit_code(e)),
        // VS-recurse-b: a call or a called group's end steps as
        // `rec_stepped` says; a limit error is one the step's fuel, less
        // one, accounts for.
        rec_inst(inst) ==> rec_stepped(old(m), final(m), r, inst),
        rec_inst(inst) ==> (r matches Err(e) ==> (limit_code(e) ==> old(m).over(e, vm_units(old(m), inst) - 1))),
{
    proof {
        reveal(group_ended);
    }
    match inst {
        Inst::Recurse { group, target, returns } => call(m, group, idx(target)?, returns),
        Inst::GroupEnd { group } => group_end(m, group),
        Inst::Cond { cond, no } => {
            proof {
                reveal(Machine::cond_stepped);
                let cs = m.config().slots;
                assert forall|i: int| 0 <= i < m.state.slots@.len() implies (#[trigger] m.state.slots@[i] is Some) == (
                cs[i] is Some) by {}
                lemma_cond_same(*m.prog, m.state.slots@, cs, cond);
                if cond_r_inst(inst) && cond_r_pre(&*m) {
                    lemma_cond_r_reads(&*m);
                }
            }
            if condition(m.prog, m.state, cond)? {
                Ok(Step::Next)
            } else {
                Ok(Step::Goto(idx(no)?))
            }
        },
        _ => Err(INTERNAL),
    }
}

/// The record at `b` heads a typed chain: it is typed, and so is the chain
/// of its parent, which lies below it.
proof fn lemma_parent<U>(p: &Program<U>, ext: Seq<usize>, b: usize, s: nat, g: nat, t: Seq<bool>, n: int)
    requires
        chain_ok(p, ext, Some(b), s, g, t, n),
    ensures
        rec_typed(ext, b as int, s, g, t, n),
        b + PARENT < ext.len(),
        chain_ok(p, ext, opt_spec(ext[b + PARENT]), s, g, t, n),
        rec_header(p, ext, b as int, n),
        opt_spec(ext[b + PARENT]) matches Some(q) ==> q + rec_size(s, g) <= b,
{
}

/// The record `call` wrote at `base`, on top of the typed stack `a`, heads a
/// typed chain.
proof fn lemma_new_record<U>(
    p: &Program<U>,
    a: Seq<usize>,
    b: Seq<usize>,
    base: usize,
    rec: Option<usize>,
    s: nat,
    g: nat,
    t: Seq<bool>,
    n: int,
)
    requires
        chain_ok(p, a, rec, s, g, t, n),
        base == a.len(),
        b.len() == base + rec_size(s, g),
        agree(a, b, base as int),
        b[base + PARENT] == (match rec {
            Some(x) => x,
            None => NONE,
        }),
        rec_header(p, b, base as int, n),
        forall|j: int| base + SAVED <= j < base + SAVED + s ==> slot_within(opt_spec(#[trigger] b[j]), n),
        forall|j: int|
            base + SAVED + s <= j < base + rec_size(s, g) && pos_reg(t, j - (base + SAVED + s)) ==> #[trigger] b[j]
                <= n,
    ensures
        chain_ok(p, b, Some(base), s, g, t, n),
{
    lemma_chain_len(p, a, rec, s, g, t, n);
    if let Some(x) = rec {
        assert(opt_spec(b[base + PARENT]) == Some(x));
        lemma_chain_agree(p, a, b, base as int, rec, s, g, t, n);
    } else {
        assert(opt_spec(b[base + PARENT]) is None);
    }
}

/// A typed stack's recursion frames name records below its end.
proof fn lemma_frames_below<U>(
    p: &Program<U>,
    ext: Seq<usize>,
    stack: Seq<Frame>,
    rec: Option<usize>,
    s: nat,
    g: nat,
    t: Seq<bool>,
    n: int,
)
    requires
        ext_ok(p, ext, stack, rec, s, g, t, n),
    ensures
        forall|i: int| 0 <= i < stack.len() && is_rec(#[trigger] stack[i]) ==> aux_of(stack[i]) + rec_size(s, g) <= ext.len(),
{
    assert forall|i: int| 0 <= i < stack.len() && is_rec(#[trigger] stack[i]) implies aux_of(stack[i]) + rec_size(s, g)
        <= ext.len() by {
        lemma_chain_len(p, ext, Some(aux_of(stack[i])), s, g, t, n);
    }
}

/// The call frame of a record `call` wrote at `base`, the end of the typed
/// stack `a`, may sit on the stack.
proof fn lemma_call_frame<U>(
    p: &Program<U>,
    a: Seq<usize>,
    b: Seq<usize>,
    stack: Seq<Frame>,
    rec: Option<usize>,
    pc: u32,
    base: usize,
    s: nat,
    g: nat,
    t: Seq<bool>,
    n: int,
)
    requires
        ext_ok(p, a, stack, rec, s, g, t, n),
        base == a.len(),
        chain_ok(p, b, Some(base), s, g, t, n),
        calls(p, pc),
        b[base + RETURN_PC] == pc + 1,
    ensures
        rec_frame_ok(p, b, stack, pc, base, s, g, t, n),
{
    lemma_frames_below(p, a, stack, rec, s, g, t, n);
}

/// Popping a call frame drops its record: the stack below it stays typed,
/// as does the parent chain it hands back.
proof fn lemma_drop_call<U>(
    p: &Program<U>,
    e: Seq<usize>,
    stack: Seq<Frame>,
    rec: Option<usize>,
    pc: u32,
    aux: usize,
    s: nat,
    g: nat,
    t: Seq<bool>,
    n: int,
)
    requires
        ext_ok(p, e, stack, rec, s, g, t, n),
        rec_frame_ok(p, e, stack, pc, aux, s, g, t, n),
        calls(p, pc),
        rec matches Some(x) ==> x + rec_size(s, g) <= aux,
    ensures
        aux <= e.len(),
        ext_ok(p, e.subrange(0, aux as int), stack, rec, s, g, t, n),
{
    let e2 = e.subrange(0, aux as int);
    lemma_chain_len(p, e, Some(aux), s, g, t, n);
    assert(agree(e, e2, aux as int));
    lemma_chain_agree(p, e, e2, aux as int, rec, s, g, t, n);
    assert forall|j: int| 0 <= j < stack.len() && is_rec(#[trigger] stack[j]) implies rec_frame_ok(
        p,
        e2,
        stack.subrange(0, j),
        pc_of(stack[j]),
        aux_of(stack[j]),
        s,
        g,
        t,
        n,
    ) by {
        lemma_chain_agree(p, e, e2, aux as int, Some(aux_of(stack[j])), s, g, t, n);
    }
}

/// Backtracking reached a recursion frame (the trail is already undone to
/// the frame's mark).
pub(crate) fn backtrack<U: CodeUnit>(m: &mut Machine<'_, '_, U>, frame: Frame) -> (r: Result<Backtrack, i32>)
    requires
        old(m).window(),
        old(m).ext_ok(),
        old(m).ext_pushable(frame),
    ensures
        r is Ok ==> final(m).no_gain_len(old(m)),
        r matches Ok(b) ==> b is Continue,
        // VS-recurse-b: what the state model's backtracking reads.
        rec_backed(old(m), final(m), r, frame),
{
    proof {
        reveal(rec_backed);
    }
    let ghost a = *m;
    layouts();
    // (`let Frame::Group { kind: GroupKind::Recurse, pc, aux, .. } = frame else`.)
    let (pc, aux) = match frame {
        Frame::Group { kind: GroupKind::Recurse, pc, aux, .. } => (pc, aux),
        _ => return Err(INTERNAL),
    };
    // Only the words backtracking needs (#1876).
    let rec = record_back(&m.state.ext, aux)?;
    let ghost s = m.state.slots@.len();
    let ghost g = m.state.regs@.len();
    let ghost e0 = m.state.ext@;
    proof {
        lemma_parent(m.prog, e0, aux, s, g, m.pos_regs@, m.whole@.len() as int);
    }
    match m.prog.insts.get(idx(pc)?) {
        // The call frame: the recursion has failed.
        Some(Inst::Recurse { .. }) => {
            m.state.recursion = rec.parent;
            proof {
                lemma_ext_rec(m.prog, e0, m.state.stack@, old(m).state.recursion, rec.parent, s, g, m.pos_regs@, m.whole@.len() as int);
            }
            set_innermost(m, rec.group, rec.prev_same)?;
            let ghost was = m.state.ext@.len();
            proof {
                lemma_drop_call(m.prog, e0, m.state.stack@, rec.parent, pc, aux, s, g, m.pos_regs@, m.whole@.len() as int);
            }
            m.state.ext.truncate(aux);
            proof {
                lemma_mul_le(m.state.ext@.len() as int, was as int, vstd::layout::size_of::<usize>() as int);
                assert(m.state.ext@ =~= e0.subrange(0, aux as int));
            }
        },
        // The return frame: back inside the recursion, which tries its
        // remaining choices.
        Some(Inst::GroupEnd { .. }) => {
            m.state.recursion = Some(aux);
            proof {
                lemma_ext_rec(m.prog, e0, m.state.stack@, old(m).state.recursion, Some(aux), s, g, m.pos_regs@, m.whole@.len() as int);
            }
            set_innermost(m, rec.group, Some(aux))?;
        }
        _ => return Err(INTERNAL),
    }
    proof {
        lemma_core_words(&a, &*m);
        let z = spec_size_of::<usize>() as int;
        let d = m.state.ext@.len() - a.state.ext@.len();
        assert(d * z <= 0) by (nonlinear_arith)
            requires
                d <= 0,
                z >= 0,
        ;
        assert(m.core_need() <= a.core_need());
        assert(super::assert::group_kept(&a, &*m));
        assert(m.state.stack@ == a.state.stack@ && m.state.trail@ == a.state.trail@);
        assert(m.state.slots@ == a.state.slots@ && m.state.regs@ == a.state.regs@ && m.state.start == a.state.start);
        assert(*m.budget == *a.budget && m.pushed == a.pushed && m.pc == a.pc && m.pos == a.pos);
    }
    Ok(Backtrack::Continue)
}

/// A record word pushed into the room [`room_left`] says is left for the
/// record that ends at `end` (#1876).
#[inline(always)]
fn push_word<'a, 's, U: CodeUnit>(m: &mut Machine<'a, 's, U>, w: usize, Ghost(m0): Ghost<Machine<'a, 's, U>>, Ghost(end): Ghost<int>)
    requires
        old(m).window(),
        room_left(&m0, old(m), end),
        old(m).state.ext@.len() < end,
    ensures
        final(m).state.ext@ == old(m).state.ext@.push(w),
        room_left(&m0, final(m), end),
        m0.heap_ok() ==> final(m).heap_ok(),
        *final(m).budget == *old(m).budget,
        final(m).pos == old(m).pos,
        final(m).prog == old(m).prog,
        final(m).state.stack@ == old(m).state.stack@ && final(m).pushed == old(m).pushed && final(m).pc == old(m).pc,
        final(m).kept_window(old(m)),
        final(m).state.recursion == old(m).state.recursion,
        final(m).state.slots@ == old(m).state.slots@,
        final(m).state.regs@ == old(m).state.regs@,
        final(m).input == old(m).input,
        final(m).state.trail@ == old(m).state.trail@ && final(m).state.innermost@ == old(m).state.innermost@,
        final(m).state.start == old(m).state.start && final(m).in_scs == old(m).in_scs,
        final(m).state.mark == old(m).state.mark,
{
    let ghost pre = *m;
    proof {
        lemma_room_before(&m0, &*m, end);
    }
    m.push_ext_within(w);
    proof {
        lemma_room_push(&m0, &pre, &*m, end);
    }
}

/// A call record's registers, pushed into the room [`push_header`]
/// charged (#1876): the record starts at `b`, and its `s` slots are on.
#[verifier::spinoff_prover]
fn push_regs<'a, 's, U: CodeUnit>(
    m: &mut Machine<'a, 's, U>,
    Ghost(m0): Ghost<Machine<'a, 's, U>>,
    Ghost(b): Ghost<int>,
    Ghost(s): Ghost<int>,
    Ghost(inn): Ghost<int>,
    Ghost(kc): Ghost<int>,
    Ghost(header): Ghost<Seq<usize>>,
) -> (r: Result<(), i32>)
    requires
        old(m).window(),
        old(m).prog == m0.prog,
        old(m).budget.same_limits(m0.budget),
        old(m).kept_limits(&m0),
        old(m).credit() <= m0.credit(),
        old(m).state.stack@ == m0.state.stack@,
        old(m).pc == m0.pc,
        old(m).kept_window(&m0),
        *old(m).budget == *m0.budget && old(m).pushed == m0.pushed,
        old(m).state.trail@ == m0.state.trail@ && old(m).state.start == m0.state.start && old(m).in_scs == m0.in_scs,
        old(m).state.mark == m0.state.mark,
        old(m).pos == m0.pos && old(m).input == m0.input,
        old(m).state.innermost@.len() == inn,
        old(m).state.slots@ == m0.state.slots@ && old(m).state.regs@ == m0.state.regs@,
        kc >= 1 && spec_size_of::<usize>() <= 8,
        s == m0.state.slots@.len(),
        0 <= b,
        old(m).state.ext@.len() == b + SAVED + s,
        old(m).core_need() + 8 * (rec_size(m0.state.slots@.len(), m0.state.regs@.len()) - (SAVED + s)) + spec_size_of::<Frame>()
            <= m0.core_need() + unit_bytes() * kc,
        room_left(&m0, old(m), b + rec_size(m0.state.slots@.len(), m0.state.regs@.len())),
        old(m).state.ext@[b + PARENT] == header[PARENT as int],
        old(m).state.ext@[b + GROUP] == header[GROUP as int],
        old(m).state.ext@[b + RETURN_PC] == header[RETURN_PC as int],
        old(m).state.ext@[b + CALL_POS] == header[CALL_POS as int],
        old(m).state.ext@[b + RETURNS] == header[RETURNS as int],
        forall|j: int|
            b + SAVED <= j < b + SAVED + s ==> slot_within(opt_spec(#[trigger] old(m).state.ext@[j]), old(m).whole@.len() as int),
        forall|j: int|
            b + SAVED <= j < b + SAVED + s ==> #[trigger] word_slot(old(m).state.ext@[j]) == m0.config().slots[j - (b + SAVED)],
    ensures
        r matches Err(e) ==> !limit_code(e),
        r is Ok ==> final(m).window() && final(m).prog == old(m).prog,
        r is Ok ==> final(m).kept_limits(&m0) && final(m).credit() <= m0.credit(),
        r is Ok ==> final(m).state.stack@ == old(m).state.stack@ && final(m).pc == old(m).pc && final(m).kept_window(&m0),
        r is Ok ==> final(m).state.ext@.len() == old(m).state.ext@.len() + old(m).state.regs@.len(),
        r is Ok ==> agree(old(m).state.ext@, final(m).state.ext@, b),
        r is Ok ==> final(m).state.recursion == old(m).state.recursion,
        r is Ok ==> final(m).state.slots@ == old(m).state.slots@ && final(m).state.regs@ == old(m).state.regs@,
        r is Ok ==> *final(m).budget == *old(m).budget && final(m).pushed == old(m).pushed,
        r is Ok ==> final(m).state.trail@ == old(m).state.trail@ && final(m).state.start == old(m).state.start
            && final(m).in_scs == old(m).in_scs,
        r is Ok ==> final(m).state.mark == old(m).state.mark,
        r is Ok ==> final(m).pos == old(m).pos && final(m).input == old(m).input,
        r is Ok ==> final(m).state.innermost@.len() == inn,
        r is Ok ==> final(m).core_need() + spec_size_of::<Frame>() <= m0.core_need() + unit_bytes() * kc,
        r is Ok ==> final(m).state.ext@[b + PARENT] == header[PARENT as int],
        r is Ok ==> final(m).state.ext@[b + GROUP] == header[GROUP as int],
        r is Ok ==> final(m).state.ext@[b + RETURN_PC] == header[RETURN_PC as int],
        r is Ok ==> final(m).state.ext@[b + CALL_POS] == header[CALL_POS as int],
        r is Ok ==> final(m).state.ext@[b + RETURNS] == header[RETURNS as int],
        r is Ok ==> forall|j: int|
            b + SAVED <= j < b + SAVED + s ==> slot_within(opt_spec(#[trigger] final(m).state.ext@[j]), final(m).whole@.len() as int),
        r is Ok ==> forall|j: int|
            b + SAVED + s <= j < b + SAVED + s + old(m).state.regs@.len() && pos_reg(final(m).pos_regs@, j - (b + SAVED + s))
                ==> #[trigger] final(m).state.ext@[j] <= final(m).whole@.len(),
        r is Ok ==> forall|j: int|
            b + SAVED <= j < b + SAVED + s ==> #[trigger] word_slot(final(m).state.ext@[j]) == m0.config().slots[j - (b + SAVED)],
        r is Ok ==> forall|j: int|
            b + SAVED + s <= j < b + SAVED + s + old(m).state.regs@.len() ==> #[trigger] reg_word(final(m).state.ext@[j])
                == m0.config().regs[j - (b + SAVED + s)],
{
    let ghost a = *m;
    let ghost g = a.state.regs@.len();
    let ghost end = b + rec_size(m0.state.slots@.len(), m0.state.regs@.len());
    proof {
        lemma_rec_size(m0.state.slots@.len(), m0.state.regs@.len());
    }
    // The registers in one copy (#1876), into the room `room_left` says
    // is left.
    m.extend_ext_regs_within();
    proof {
        let c = b + SAVED + s;
        lemma_core_words(&a, &*m);
        assert(m.state.ext@ == a.state.ext@ + a.state.regs@);
        assert forall|j: int| 0 <= j < a.state.ext@.len() implies #[trigger] m.state.ext@[j] == a.state.ext@[j] by {}
        assert forall|j: int| c <= j < c + g implies #[trigger] m.state.ext@[j] == a.state.regs@[j - c] by {}
        assert forall|j: int| b + SAVED <= j < c implies slot_within(opt_spec(#[trigger] m.state.ext@[j]), m.whole@.len() as int) by {
            assert(m.state.ext@[j] == a.state.ext@[j]);
        }
        assert forall|j: int| b + SAVED <= j < c implies #[trigger] word_slot(m.state.ext@[j]) == m0.config().slots[j - (b + SAVED)] by {
            assert(m.state.ext@[j] == a.state.ext@[j]);
        }
        assert forall|j: int| c <= j < c + g && pos_reg(m.pos_regs@, j - c) implies #[trigger] m.state.ext@[j] <= m.whole@.len() by {
            assert(m.state.ext@[j] == a.state.regs@[j - c]);
        }
        assert forall|j: int| c <= j < c + g implies #[trigger] reg_word(m.state.ext@[j]) == m0.config().regs[j - c] by {
            assert(m.state.ext@[j] == a.state.regs@[j - c]);
        }
    }
    Ok(())
}

/// A call record's start (#1876): room for its `words` words on the ext
/// stack, charged to the heap limit at once, and its header pushed into
/// it. `m0` is the machine at the `Recurse`, `inn` the innermost table's
/// length and `kc` the call's cost.
#[verifier::spinoff_prover]
fn push_header<'a, 's, U: CodeUnit>(
    m: &mut Machine<'a, 's, U>,
    header: &[usize; 8],
    words: usize,
    Ghost(m0): Ghost<Machine<'a, 's, U>>,
    Ghost(inn): Ghost<int>,
    Ghost(kc): Ghost<int>,
) -> (r: Result<(), i32>)
    requires
        old(m).window(),
        old(m).prog == m0.prog,
        old(m).budget.same_limits(m0.budget),
        old(m).kept_limits(&m0),
        old(m).credit() <= m0.credit(),
        old(m).state.stack@ == m0.state.stack@,
        old(m).pc == m0.pc,
        old(m).kept_window(&m0),
        *old(m).budget == *m0.budget && old(m).pushed == m0.pushed,
        old(m).state.trail@ == m0.state.trail@ && old(m).state.start == m0.state.start && old(m).in_scs == m0.in_scs,
        old(m).state.mark == m0.state.mark,
        old(m).pos == m0.pos && old(m).input == m0.input,
        old(m).state.innermost@.len() == inn,
        old(m).state.slots@ == m0.state.slots@ && old(m).state.regs@ == m0.state.regs@,
        kc >= 1 && spec_size_of::<usize>() <= 8,
        words == SAVED + m0.state.slots@.len() + m0.state.regs@.len(),
        old(m).core_need() + 8 * rec_size(m0.state.slots@.len(), m0.state.regs@.len()) + spec_size_of::<Frame>()
            <= m0.core_need() + unit_bytes() * kc,
    ensures
        r matches Err(e) ==> (limit_code(e) ==> m0.over(e, kc - 1)),
        r is Ok ==> final(m).window() && final(m).prog == old(m).prog,
        r is Ok ==> final(m).kept_limits(&m0) && final(m).credit() <= m0.credit(),
        r is Ok ==> final(m).state.stack@ == old(m).state.stack@ && final(m).pc == old(m).pc && final(m).kept_window(&m0),
        r is Ok ==> final(m).state.ext@.len() == old(m).state.ext@.len() + 8,
        r is Ok ==> agree(old(m).state.ext@, final(m).state.ext@, old(m).state.ext@.len() as int),
        r is Ok ==> final(m).state.recursion == old(m).state.recursion,
        r is Ok ==> final(m).state.slots@ == old(m).state.slots@ && final(m).state.regs@ == old(m).state.regs@,
        r is Ok ==> *final(m).budget == *old(m).budget && final(m).pushed == old(m).pushed,
        r is Ok ==> final(m).state.trail@ == old(m).state.trail@ && final(m).state.start == old(m).state.start
            && final(m).in_scs == old(m).in_scs,
        r is Ok ==> final(m).state.mark == old(m).state.mark,
        r is Ok ==> final(m).pos == old(m).pos && final(m).input == old(m).input,
        r is Ok ==> final(m).state.innermost@.len() == inn,
        r is Ok ==> final(m).core_need() + 8 * (rec_size(old(m).state.slots@.len(), old(m).state.regs@.len()) - 8)
            + spec_size_of::<Frame>() <= m0.core_need() + unit_bytes() * kc,
        r is Ok ==> room_left(&m0, final(m), old(m).state.ext@.len() + rec_size(old(m).state.slots@.len(), old(m).state.regs@.len())),
        r is Ok ==> final(m).state.ext@[old(m).state.ext@.len() + PARENT] == header@[PARENT as int],
        r is Ok ==> final(m).state.ext@[old(m).state.ext@.len() + GROUP] == header@[GROUP as int],
        r is Ok ==> final(m).state.ext@[old(m).state.ext@.len() + RETURN_PC] == header@[RETURN_PC as int],
        r is Ok ==> final(m).state.ext@[old(m).state.ext@.len() + CALL_POS] == header@[CALL_POS as int],
        r is Ok ==> final(m).state.ext@[old(m).state.ext@.len() + RETURNS] == header@[RETURNS as int],
{
    let ghost a = *m;
    let ghost base = m.state.ext.len();
    let ghost s = m0.state.slots@.len();
    let ghost g = m0.state.regs@.len();
    proof {
        lemma_rec_size(s, g);
        lemma_reserve_hit(&m0, &a, words as int, kc - 1);
    }
    m.reserve_ext(words)?;
    proof {
        lemma_core_words(&a, &*m);
        lemma_room_reserved(&m0, &*m, words as int);
    }
    // The header in one copy (#1876).
    let ghost pre = *m;
    m.extend_ext_within(header);
    proof {
        lemma_core_words(&pre, &*m);
        assert(m.state.ext@ == a.state.ext@ + header@);
    }
    Ok(())
}

/// `Recurse`: saves the caller's state and enters the group.
#[verifier::spinoff_prover]
fn call<U: CodeUnit>(m: &mut Machine<'_, '_, U>, group: u32, target: usize, returns: Option<u32>) -> (r: Result<
    Step,
    i32,
>)
    requires
        old(m).window(),
        !old(m).covered(),
        old(m).ext_ok(),
        (old(m).pc as int) < old(m).prog.insts@.len(),
        old(m).prog.insts@[old(m).pc as int] matches Inst::Recurse { group: g, .. } && g == group,
        old(m).prog.insts@[old(m).pc as int] matches Inst::Recurse { returns: l, .. } && l == returns,
    ensures
        r is Ok ==> final(m).step_from(old(m)),
        // VS-recurse-b: what the state model's `Recurse` arm reads.
        called(old(m), final(m), r, group, target, returns),
{
    let pos = m.pos;
    let ghost m0 = *m;
    let ghost kc = call_cost(m0.config(), group) as int;
    proof {
        lemma_unit_room(kc);
        assert(m0.config().slots.len() == m0.state.slots@.len());
        assert(m0.config().regs.len() == m0.state.regs@.len());
    }
    // The call frame's instruction index (`push_group` takes it as a `u32`).
    let pc32 = u32::try_from(m.pc).map_err(|_| -> (e: i32) ensures e == INTERNAL { INTERNAL })?;
    let g = idx(group)?;
    proof {
        let x = ((g + 1) - m.state.innermost@.len()) * spec_size_of::<usize>();
        assert(x <= 8 * (g + 1)) by (nonlinear_arith)
            requires
                x == ((g + 1) - m.state.innermost@.len()) * spec_size_of::<usize>(),
                0 <= spec_size_of::<usize>() <= 8,
                m.state.innermost@.len() >= 0,
                g >= 0,
        ;
        lemma_hit_over(&m0, &*m, x, kc - 1);
    }
    m.grow_innermost(g.checked_add(1).ok_or(INTERNAL)?, NONE)?;
    let ghost m1 = *m;
    proof {
        assert(m1.state.ext@ == m0.state.ext@);
        lemma_core_words(&m0, &m1);
        let d = inn_len(&m1) - inn_len(&m0);
        assert((ext_len(&m1) - ext_len(&m0)) * spec_size_of::<usize>() == 0) by (nonlinear_arith)
            requires
                ext_len(&m1) == ext_len(&m0),
        ;
        assert(d * spec_size_of::<usize>() <= (g + 1) * spec_size_of::<usize>()) by (nonlinear_arith)
            requires
                d <= g + 1,
                spec_size_of::<usize>() >= 0,
        ;
        assert(m1.core_need() <= m0.core_need() + (g + 1) * spec_size_of::<usize>());
        assert((g + 1) * spec_size_of::<usize>() <= 8 * (g + 1)) by (nonlinear_arith)
            requires
                spec_size_of::<usize>() <= 8,
                g >= 0,
        ;
    }
    let prev_same = opt(*m.state.innermost.get(g).ok_or(INTERNAL)?);
    if !m.input.flags.disable_recurseloop_check {
        check_loop(m.state, prev_same, pos)?;
    }
    let base = m.state.ext.len();
    let ghost e1 = m.state.ext@;
    let ghost rec1 = m.state.recursion;
    let ghost slots1 = m.state.slots@;
    let ghost regs1 = m.state.regs@;
    proof {
        assert(ext_ok(m0.prog, e1, m0.state.stack@, rec1, slots1.len(), regs1.len(), m0.pos_regs@, m0.whole@.len() as int));
        // The room the record's words and the frame take, out of the
        // call's fuel (VS8).
        assert(m.core_need() == m1.core_need());
        assert(m.core_need() + 8 * rec_size(slots1.len(), regs1.len()) + spec_size_of::<Frame>() <= m0.core_need()
            + unit_bytes() * kc);
    }
    // (`returns.map_or(Ok(NONE), idx)?`.)
    let returns_word = match returns {
        Some(l) => idx(l)?,
        None => NONE,
    };
    let header = [
        idx(group)?,
        m.pc.checked_add(1).ok_or(INTERNAL)?,
        pos,
        m.state.recursion.unwrap_or(NONE),
        returns_word,
        idx(m.state.capture_last)?,
        m.state.last_used,
        prev_same.unwrap_or(NONE),
    ];
    // The record's words are charged and given room at once (#1876).
    let words = SAVED.checked_add(m.state.slots.len()).ok_or(INTERNAL)?.checked_add(m.state.regs.len()).ok_or(INTERNAL)?;
    // The record's room, charged at once (#1876), and its header.
    push_header(m, &header, words, Ghost(m0), Ghost(m1.state.innermost@.len() as int), Ghost(kc))?;
    // (A `for i in 0..m.state.slots.len()` loop.)
    let slots = m.state.slots.len();
    let mut i: usize = 0;
    while i < slots
        invariant
            m.window(),
            m.prog == m0.prog,
            m.budget.same_limits(m0.budget),
            m.kept_limits(&m0),
            m.credit() <= m0.credit(),
            m.state.stack@ == m0.state.stack@,
            m.pc == m0.pc,
            m.kept_window(&m0),
            i <= slots,
            m.state.ext@.len() == base + SAVED + i,
            agree(e1, m.state.ext@, base as int),
            m.state.recursion == rec1,
            m.state.slots@ == slots1,
            m.state.regs@ == regs1,
            *m.budget == *m0.budget && m.pushed == m0.pushed,
            m.state.trail@ == m0.state.trail@ && m.state.start == m0.state.start && m.in_scs == m0.in_scs,
            m.state.mark == m0.state.mark,
            m.pos == m0.pos && m.input == m0.input,
            m.state.innermost@.len() == m1.state.innermost@.len(),
            kc == call_cost(m0.config(), group) as int && kc >= 1 && spec_size_of::<usize>() <= 8,
            m0 == *old(m) && slots1 == m0.state.slots@ && regs1 == m0.state.regs@,
            m.core_need() + 8 * (rec_size(slots1.len(), regs1.len()) - (m.state.ext@.len() - base)) + spec_size_of::<Frame>()
                <= m0.core_need() + unit_bytes() * kc,
            room_left(&m0, &*m, base + rec_size(slots1.len(), regs1.len())),
            slots == slots1.len(),
            m.state.ext@[base + PARENT] == header@[PARENT as int],
            m.state.ext@[base + GROUP] == header@[GROUP as int],
            m.state.ext@[base + RETURN_PC] == header@[RETURN_PC as int],
            m.state.ext@[base + CALL_POS] == header@[CALL_POS as int],
            m.state.ext@[base + RETURNS] == header@[RETURNS as int],
            forall|j: int|
                base + SAVED <= j < base + SAVED + i ==> slot_within(opt_spec(#[trigger] m.state.ext@[j]), m.whole@.len() as int),
            forall|j: int|
                base + SAVED <= j < base + SAVED + i ==> #[trigger] word_slot(m.state.ext@[j]) == m0.config().slots[j - (base + SAVED)],
        decreases slots - i,
    {
        let word = encode(m.slot(i)?)?;
        let ghost pre = *m;
        proof {
            lemma_rec_size(slots1.len(), regs1.len());
        }
        push_word(m, word, Ghost(m0), Ghost(base + rec_size(slots1.len(), regs1.len())));
        proof {
            lemma_core_words(&pre, &*m);
            assert(word_slot(m.state.ext@[base + SAVED + i]) == m0.config().slots[i as int]);
            assert forall|j: int| base + SAVED <= j < base + SAVED + i + 1 implies #[trigger] word_slot(m.state.ext@[j])
                == m0.config().slots[j - (base + SAVED)] by {
                if j < base + SAVED + i {
                    assert(m.state.ext@[j] == pre.state.ext@[j]);
                }
            }
        }
        i += 1;
    }
    // The registers, into the record's room (#1876).
    push_regs(m, Ghost(m0), Ghost(base as int), Ghost(slots as int), Ghost(m1.state.innermost@.len() as int), Ghost(kc), Ghost(header@))?;
    proof {
        let s = slots1.len();
        let g = regs1.len();
        let t = m.pos_regs@;
        let n = m.whole@.len() as int;
        assert(rec_size(s, g) == SAVED + s + g);
        assert(rec_header(m.prog, m.state.ext@, base as int, n));
        lemma_new_record(m.prog, e1, m.state.ext@, base, rec1, s, g, t, n);
        lemma_call_frame(m.prog, e1, m.state.ext@, m.state.stack@, rec1, pc32, base, s, g, t, n);
        // The record's words, as `called` reads them.
        vstd::std_specs::vec::axiom_spec_len(&m.state.ext);
        lemma_chain_len(m0.prog, e1, rec1, s, g, t, n);
        assert(opt_spec(m.state.ext@[base + PARENT]) == rec1);
        assert(opt_spec(m.state.ext@[base + RETURNS]) == ret_word(returns));
        assert(saved_ok(m.state.ext@, base as int, m0.config(), s, g));
        lemma_hit_over(&m0, &*m, spec_size_of::<Frame>() as int, kc - 1);
    }
    let ghost pre = *m;
    m.push_group(GroupKind::Recurse, pc32 as usize, pos, base)?;
    m.state.recursion = Some(base);
    proof {
        lemma_ext_rec(
            m.prog,
            m.state.ext@,
            m.state.stack@,
            rec1,
            Some(base),
            slots1.len(),
            regs1.len(),
            m.pos_regs@,
            m.whole@.len() as int,
        );
    }
    let ghost mid = *m;
    set_innermost(m, group, Some(base))?;
    proof {
        reveal(called_ok);
        lemma_core_words(&mid, &*m);
        assert(m.state.stack@ == pre.state.stack@.push(
            Frame::Group {
                kind: GroupKind::Recurse,
                pc: m0.pc as u32,
                pos: m0.pos,
                trail: m0.state.trail@.len() as usize,
                aux: base,
            },
        ));
        assert(m.within(&m0, kc));
    }
    Ok(Step::Goto(target))
}

/// Sets the innermost active recursion into `group`.
fn set_innermost<U: CodeUnit>(m: &mut Machine<'_, '_, U>, group: u32, base: Option<usize>) -> (r: Result<(), i32>)
    requires
        old(m).window(),
    ensures
        r is Ok ==> final(m).same_run(old(m)),
        final(m).input == old(m).input,
        final(m).pos == old(m).pos,
        final(m).same_ext(old(m)),
        // VS-recurse-b: what the state model reads, and the memory, kept.
        r matches Err(e) ==> !limit_code(e),
        final(m).same_vecs_but_innermost(old(m)),
        r is Ok ==> final(m).state.innermost@.len() == old(m).state.innermost@.len(),
        final(m).state.start == old(m).state.start && final(m).in_scs == old(m).in_scs,
        final(m).state.stack@ == old(m).state.stack@ && *final(m).budget == *old(m).budget && final(m).pushed == old(m).pushed,
        final(m).prog == old(m).prog && final(m).whole == old(m).whole && final(m).floor == old(m).floor
            && final(m).true_end_extra == old(m).true_end_extra && final(m).pc == old(m).pc,
{
    let slot = m.state.innermost.get_mut(idx(group)?).ok_or(INTERNAL)?;
    *slot = base.unwrap_or(NONE);
    Ok(())
}

/// `GroupEnd`: returns from the innermost recursion if it is into `group`.
fn group_end<U: CodeUnit>(m: &mut Machine<'_, '_, U>, group: u32) -> (r: Result<Step, i32>)
    requires
        old(m).window(),
        !old(m).covered(),
        old(m).ext_ok(),
        (old(m).pc as int) < old(m).prog.insts@.len(),
        old(m).prog.insts@[old(m).pc as int] matches Inst::GroupEnd { group: g } && g == group,
    ensures
        r is Ok ==> final(m).step_from(old(m)),
        r matches Ok(Step::Goto(t)) ==> returns_after(old(m).prog, t as int, group),
        // VS-recurse-b: what the state model's `GroupEnd` arm reads.
        group_ended(old(m), final(m), r, group),
{
    proof {
        reveal(group_ended);
    }
    let ghost a = *m;
    // (`let Some(base) = m.state.recursion else`.)
    let base = match m.state.recursion {
        Some(b) => b,
        None => return Ok(Step::Next),
    };
    let rec = record(&m.state.ext, base)?;
    if rec.group != group {
        return Ok(Step::Next);
    }
    let ghost s = m.state.slots@.len();
    let ghost g = m.state.regs@.len();
    let ghost e0 = m.state.ext@;
    let ghost list = rec_list(*a.prog, rec.returns);
    let ghost kr = ret_cost(a.config(), list) as int;
    proof {
        vstd::std_specs::vec::axiom_spec_len(&m.state.trail);
        lemma_parent(m.prog, e0, base, s, g, m.pos_regs@, m.whole@.len() as int);
        assert(a.config().slots.len() == s && a.config().regs.len() == g);
        lemma_unit_room(kr);
        lemma_hit_over(&a, &a, spec_size_of::<Frame>() as int, kr - 1);
    }
    // The return frame: its instruction is this `GroupEnd`, so it is not a
    // call frame, and its record is the innermost recursion's.
    m.push_group(GroupKind::Recurse, m.pc, m.pos, base)?;
    let ghost a1 = *m;
    proof {
        let f = Frame::Group { kind: GroupKind::Recurse, pc: a.pc as u32, pos: a.pos, trail: a.state.trail@.len() as usize, aux: base };
        assert(m.state.stack@ == a.state.stack@.push(f));
        if marks_sorted(a.state.stack@, a.state.trail@.len() as int) {
            super::spec::lemma_snaps_push(a.state.stack@, a.state.trail@, a.config(), f);
            assert(super::spec::moved(a.config(), a.pc as int, a.pos as int) == a.config());
            assert(a1.config().slots =~= a.config().slots);
            assert(a1.config().regs =~= a.config().regs);
            assert(a1.config() == a.config());
            assert(snaps_of(&a1) == snaps_of(&a).push(ChoiceC::Rec(a.config())));
        }
        lemma_hit_over(&a, &a1, restore_bytes(s as int, g as int, list.len() as int), kr - 1);
        reveal(restored);
    }
    restore(m, base, &rec)?;
    let ghost a2 = *m;
    proof {
        reveal(Machine::snaps_kept);
    }
    m.state.recursion = rec.parent;
    proof {
        lemma_ext_rec(m.prog, e0, m.state.stack@, Some(base), rec.parent, s, g, m.pos_regs@, m.whole@.len() as int);
    }
    let ghost a3 = *m;
    set_innermost(m, group, rec.prev_same)?;
    proof {
        lemma_snaps_same(&a2, &*m);
        reveal(Machine::snaps_kept);
        lemma_core_trail(&a2, &*m);
        assert(m.config().slots =~= a2.config().slots);
        assert(m.config().regs =~= a2.config().regs);
        assert(m.within(&a, kr));
    }
    Ok(Step::Goto(rec.return_pc))
}

/// The innermost recursion of `a` is a call into `group`, so its
/// `GroupEnd` returns (`group_end`).
pub(crate) open spec fn returns_at<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, group: u32) -> bool {
    a.state.recursion matches Some(base) && base + GROUP < a.state.ext@.len() && a.state.ext@[base + GROUP] as int == group as int
}

/// The return list of `a`'s innermost recursion, as its record names it.
pub(crate) open spec fn ret_list_of<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>) -> Seq<u32> {
    rec_list(*a.prog, opt_spec(a.state.ext@[a.state.recursion->Some_0 + RETURNS]))
}

/// The fuel a recursion's step from `a` takes, as the VM sees it
/// (VS-recurse-b): a call's [`call_cost`], a return's [`ret_cost`] with
/// the record's return list, and one for a `GroupEnd` that goes on.
pub(crate) open spec fn vm_units<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, inst: Inst) -> nat {
    match inst {
        Inst::Recurse { group, .. } => call_cost(a.config(), group),
        Inst::GroupEnd { group } => if returns_at(a, group) {
            ret_cost(a.config(), ret_list_of(a))
        } else {
            1
        },
        _ => 1,
    }
}

/// What `step` ensures of a recursion's instruction from `a`, ending as
/// `b` with `r` (VS-recurse-b): [`called`] or [`group_ended`].
pub(crate) open spec fn rec_stepped<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>, inst: Inst) -> bool {
    &&& inst matches Inst::Recurse { group, target, returns } ==> called(a, b, r, group, target as usize, returns)
    &&& inst matches Inst::GroupEnd { group } ==> group_ended(a, b, r, group)
}

/// What `backtrack` does from `a` onto the recursion frame `f` popped from
/// its stack, ending as `b` with `r` (VS-recurse-b): onto a call frame,
/// the record's parent is the innermost recursion and the ext stack is cut
/// to the record; onto a return frame, its record is the innermost
/// recursion again. Nothing else the state model reads changes, nothing
/// is charged, and no error is a limit's.
#[verifier::opaque]
pub(crate) open spec fn rec_backed<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Backtrack, i32>, f: Frame) -> bool {
    &&& r matches Err(e) ==> !limit_code(e)
    &&& r is Ok ==> {
        &&& is_rec(f)
        &&& if calls(a.prog, pc_of(f)) {
            &&& aux_of(f) + PARENT < a.state.ext@.len()
            &&& b.state.recursion == opt_spec(a.state.ext@[aux_of(f) + PARENT])
            &&& b.state.ext@ == a.state.ext@.subrange(0, aux_of(f) as int)
        } else {
            &&& b.state.recursion == Some(aux_of(f))
            &&& b.state.ext@ == a.state.ext@
        }
        &&& b.state.stack@ == a.state.stack@
        &&& b.state.trail@ == a.state.trail@
        &&& b.state.slots@ == a.state.slots@
        &&& b.state.regs@ == a.state.regs@
        &&& b.state.start == a.state.start
        &&& b.state.mark == a.state.mark
        &&& b.state.innermost@.len() == a.state.innermost@.len()
        &&& *b.budget == *a.budget
        &&& b.pushed == a.pushed
        &&& b.core_need() <= a.core_need()
        &&& super::assert::group_kept(a, b)
        &&& b.pc == a.pc
        &&& b.pos == a.pos
    }
}

/// What `group_end` does from `a` at the `GroupEnd` of `group`, ending as
/// `b` with `r` (VS-recurse-b). When the innermost recursion is not into
/// `group`, it goes on past it with everything kept. Otherwise it pushes
/// the return frame, at the `GroupEnd` and its position, marked with the
/// trail's length, whose `aux` is the innermost recursion's record: the
/// snapshots gain the return's mark at `a`'s state. The registers and
/// slots are the record's but the return list's groups' ([`restore`]),
/// every write on the trail, the record's parent is the innermost
/// recursion, and it goes on at the record's return address, within the
/// return's cost in fuel ([`ret_cost`]); a limit error is one fewer steps
/// account for. Opaque, so that `run`'s other turns do not unfold it.
#[verifier::opaque]
pub(crate) open spec fn group_ended<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>, group: u32) -> bool {
    let ext = a.state.ext@;
    let ret = a.state.recursion matches Some(base) && base + GROUP < ext.len() && ext[base + GROUP] as int == group as int;
    &&& !ret ==> (r is Ok ==> r == Ok::<Step, i32>(Step::Next) && *b == *a)
    &&& !ret ==> (r matches Err(e) ==> !limit_code(e))
    &&& ret ==> {
        let base = a.state.recursion->Some_0;
        let s = a.state.slots@.len();
        let g = a.state.regs@.len();
        let list = rec_list(*a.prog, opt_spec(ext[base + RETURNS]));
        let kr = ret_cost(a.config(), list);
        &&& r matches Err(e) ==> (limit_code(e) ==> a.over(e, kr - 1))
        &&& r is Ok ==> {
            &&& r == Ok::<Step, i32>(Step::Goto(ext[base + RETURN_PC]))
            &&& base + rec_size(s, g) <= ext.len()
            &&& a.pc <= u32::MAX
            &&& b.state.stack@ == a.state.stack@.push(
                Frame::Group {
                    kind: GroupKind::Recurse,
                    pc: a.pc as u32,
                    pos: a.pos,
                    trail: a.state.trail@.len() as usize,
                    aux: base,
                },
            )
            &&& marks_sorted(a.state.stack@, a.state.trail@.len() as int) ==> snaps_of(b) == snaps_of(a).push(ChoiceC::Rec(a.config()))
                && marks_sorted(b.state.stack@, b.state.trail@.len() as int)
            &&& b.config() == Config {
                pc: a.pc as int,
                pos: a.pos as int,
                regs: saved_regs_of(ext, base as int, s, g),
                slots: ret_slots(saved_slots_of(ext, base as int, s), a.config().slots, list),
                start: a.state.start as int,
                mark: a.config().mark,
            }
            &&& b.state.slots@.len() == s
            &&& b.state.regs@.len() == g
            &&& b.state.ext@ == ext
            &&& b.state.recursion == opt_spec(ext[base + PARENT])
            &&& b.pc == a.pc
            &&& b.pos == a.pos
            &&& super::assert::group_kept(a, b)
            &&& b.pushed == 1
            &&& b.within(a, kr as int)
        }
    }
}

/// What `restore`'s loops keep of its start `a` (VS-recurse-b): the
/// record at `base` is typed in the ext stack `e0` it started with,
/// `scratch` is that stack's length, and `rb` the memory it may add.
pub(crate) open spec fn restore_fix<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    base: usize,
    rl: Seq<u32>,
    rb: int,
    e0: Seq<usize>,
    scratch: usize,
    slots: usize,
    regs: usize,
    n: int,
    t: Seq<bool>,
) -> bool {
    &&& e0 == a.state.ext@ && scratch == e0.len() && slots == a.state.slots@.len() && regs == a.state.regs@.len()
    &&& n == a.whole@.len() && t == a.pos_regs@
    &&& rb == restore_bytes(slots as int, regs as int, rl.len() as int)
    &&& rec_typed(e0, base as int, slots as nat, regs as nat, t, n)
    &&& spec_size_of::<usize>() <= 8 && 16 <= spec_size_of::<Undo>() <= 32
}

/// Restores the caller's slots, registers and `capture_last` from the
/// record at `base`, keeping the current values of the groups in the
/// record's return list. Every write is trailed (a return frame is on the
/// stack), so backtracking into the recursion undoes the restore.
///
/// The record is the innermost recursion's, so the ext stack's typing
/// ([`ext_ok`]) says what it saved is inside the subject: no word read
/// back is checked (T4a).
#[verifier::spinoff_prover]
fn restore<U: CodeUnit>(m: &mut Machine<'_, '_, U>, base: usize, rec: &Record) -> (r: Result<(), i32>)
    requires
        old(m).window(),
        old(m).ext_ok(),
        old(m).state.recursion == Some(base),
    ensures
        r is Ok ==> final(m).same_run(old(m)),
        r is Ok ==> final(m).same_ext(old(m)),
        // VS-recurse-b: what the state model's return reads.
        restored(old(m), final(m), r, base, rec_list(*old(m).prog, rec.returns)),
{
    proof {
        reveal(restored);
        lemma_unit_room(1);
    }
    let ghost a = *m;
    let ghost rl = rec_list(*a.prog, rec.returns);
    let ghost rb = restore_bytes(a.state.slots@.len() as int, a.state.regs@.len() as int, rl.len() as int);
    layouts();
    let ghost e0 = m.state.ext@;
    let ghost n = m.whole@.len() as int;
    let ghost t = m.pos_regs@;
    let prog: &Program<U> = m.prog;
    let slots = m.state.slots.len();
    let regs = m.state.regs.len();
    let scratch = m.state.ext.len();
    proof {
        lemma_parent(m.prog, e0, base, slots as nat, regs as nat, t, n);
        assert(rec_size(slots as nat, regs as nat) == SAVED + slots + regs);
    }
    // The record lies in the ext stack, so these do not overflow.
    let saved = base + SAVED;
    let saved_regs = saved + slots;
    let returned: &[u32] = match rec.returns {
        Some(list) => prog.lists.get(list).ok_or(INTERNAL)?.as_slice(),
        None => &[],
    };
    proof {
        assert(returned@ == rl);
        assert(restore_fix(&a, base, rl, rb, e0, scratch, slots, regs, n, t));
    }
    // Park the returned groups' values above the record while the rest is
    // restored.
    // (A `for &g in returned` loop, over `for slot in [s, s + 1]`.)
    let mut k: usize = 0;
    while k < returned.len()
        invariant
            m.window(),
            m.state.mark == a.state.mark,
            m.same_run(old(m)),
            scratch == e0.len(),
            agree(e0, m.state.ext@, scratch as int),
            m.state.recursion == old(m).state.recursion,
            m.state.slots@.len() == slots,
            m.state.regs@.len() == regs,
            m.whole@.len() == n,
            m.pos_regs@ == t,
            forall|j: int| scratch <= j < m.state.ext@.len() ==> slot_within(opt_spec(#[trigger] m.state.ext@[j]), n),
            m.state.trail@ == a.state.trail@ && m.state.slots@ == a.state.slots@ && m.state.regs@ == a.state.regs@,
            m.state.start == a.state.start && m.state.innermost@ == a.state.innermost@ && m.in_scs == a.in_scs,
            m.input == a.input && m.pos == a.pos,
            a == *old(m) && rl == returned@ && rl == rec_list(*a.prog, rec.returns) && restore_fix(&a, base, rl, rb, e0, scratch, slots, regs, n, t),
            m.state.ext@.len() == scratch + 2 * k,
            k <= returned@.len(),
            forall|k2: int, j2: int| 0 <= k2 < k && 0 <= j2 < 2 ==> #[trigger] parked_ok(m.state.ext@, scratch as int, a.state.slots@, rl, k2, j2),
        decreases returned@.len() - k,
    {
        proof {
            reveal(restored);
        }
        let g = returned[k];
        let s = idx(g)?.checked_mul(2).ok_or(INTERNAL)?;
        let pair = [s, s.checked_add(1).ok_or(INTERNAL)?];
        let mut j: usize = 0;
        while j < 2
            invariant
                m.window(),
                m.state.mark == a.state.mark,
                m.same_run(old(m)),
                scratch == e0.len(),
                agree(e0, m.state.ext@, scratch as int),
                m.state.recursion == old(m).state.recursion,
                m.state.slots@.len() == slots,
                m.state.regs@.len() == regs,
                m.whole@.len() == n,
                m.pos_regs@ == t,
                forall|j: int| scratch <= j < m.state.ext@.len() ==> slot_within(opt_spec(#[trigger] m.state.ext@[j]), n),
                m.state.trail@ == a.state.trail@ && m.state.slots@ == a.state.slots@ && m.state.regs@ == a.state.regs@,
                m.state.start == a.state.start && m.state.innermost@ == a.state.innermost@ && m.in_scs == a.in_scs,
                m.input == a.input && m.pos == a.pos,
                a == *old(m) && rl == returned@ && rl == rec_list(*a.prog, rec.returns) && restore_fix(&a, base, rl, rb, e0, scratch, slots, regs, n, t),
                m.state.ext@.len() == scratch + 2 * k + j,
                j <= 2,
                k < returned@.len(),
                pair@[0] == 2 * rl[k as int] && pair@[1] == 2 * rl[k as int] + 1,
                forall|k2: int, j2: int|
                    (0 <= k2 < k && 0 <= j2 < 2) || (k2 == k && 0 <= j2 < j) ==> #[trigger] parked_ok(
                        m.state.ext@,
                        scratch as int,
                        a.state.slots@,
                        rl,
                        k2,
                        j2,
                    ),
            decreases 2 - j,
        {
            proof {
                reveal(restored);
            }
            let word = encode(m.slot(pair[j])?)?;
            let ghost pre = *m;
            proof {
                lemma_core_trail(&a, &*m);
                lemma_hit_mono(&a, &*m, spec_size_of::<usize>() as int, rb);
            }
            m.push_ext(word)?;
            proof {
                assert(pair@[j as int] == 2 * rl[k as int] + j);
                lemma_park_step(pre.state.ext@, m.state.ext@, scratch as int, a.state.slots@, rl, k as int, j as int, word);
            }
            j += 1;
        }
        k += 1;
    }
    let ghost parked = m.state.ext@;
    let ghost mp = *m;
    // `capture_last` has no trail entry of its own: a no-op slot write
    // records its current value, so assigning it below is undone too.
    let s0 = m.slot(0)?;
    proof {
        lemma_core_trail(&a, &*m);
        lemma_hit_mono(&a, &*m, spec_size_of::<Undo>() as int, rb);
        lemma_snaps_same(&a, &*m);
    }
    m.set_slot(0, s0)?;
    proof {
        reveal(Machine::wrote);
        lemma_wrote_snaps(&mp, &*m);
        lemma_snaps_kept_chain(&a, &mp, &*m);
        assert(m.state.slots@ =~= a.state.slots@);
    }
    // (A `for i in 0..slots` loop.) The record saved each slot unset or
    // inside the subject (`rec_typed`).
    let mut i: usize = 0;
    while i < slots
        invariant
            m.window(),
            m.state.mark == a.state.mark,
            m.same_run(old(m)),
            m.state.ext@ == parked,
            a == *old(m) && rl == returned@ && rl == rec_list(*a.prog, rec.returns) && restore_fix(&a, base, rl, rb, e0, scratch, slots, regs, n, t),
            saved == base + SAVED && saved_regs == saved + slots,
            agree(e0, parked, scratch as int) && parked.len() == scratch + 2 * rl.len(),
            forall|j: int| scratch <= j < parked.len() ==> slot_within(opt_spec(#[trigger] parked[j]), n),
            forall|k2: int, j2: int|
                0 <= k2 < rl.len() && 0 <= j2 < 2 ==> #[trigger] parked_ok(parked, scratch as int, a.state.slots@, rl, k2, j2),
            m.state.recursion == old(m).state.recursion,
            m.state.slots@.len() == slots,
            m.state.regs@.len() == regs,
            m.whole@.len() == n,
            m.pos_regs@ == t,
            m.snaps_kept(&a),
            m.state.regs@ == a.state.regs@ && m.state.start == a.state.start && m.state.innermost@ == a.state.innermost@,
            m.in_scs == a.in_scs && m.input == a.input && m.pos == a.pos,
            m.state.trail@.len() <= a.state.trail@.len() + 1 + i,
            i <= slots,
            forall|q: int| 0 <= q < slots ==> #[trigger] m.config().slots[q] == if q < i {
                saved_slots_of(e0, base as int, slots as nat)[q]
            } else {
                a.config().slots[q]
            },
        decreases slots - i,
    {
        proof {
            reveal(restored);
        }
        let v = opt(word(&m.state.ext, saved + i)?);
        proof {
            assert(parked[saved + i] == e0[saved + i]);
        }
        let ghost pre = *m;
        if m.slot(i)? != v {
            proof {
                lemma_core_trail(&a, &*m);
                lemma_hit_mono(&a, &*m, spec_size_of::<Undo>() as int, rb);
            }
            m.set_slot(i, v)?;
            proof {
                reveal(Machine::wrote);
                lemma_wrote_snaps(&pre, &*m);
                lemma_snaps_kept_chain(&a, &pre, &*m);
            }
        }
        proof {
            let sv = saved_slots_of(e0, base as int, slots as nat);
            assert(m.config().slots =~= pre.config().slots.update(i as int, sv[i as int]));
            lemma_prefix_step(m.config().slots, pre.config().slots, sv, a.config().slots, i as int);
        }
        i += 1;
    }
    proof {
        assert(m.config().slots =~= saved_slots_of(e0, base as int, slots as nat));
    }
    // (A `for r in 0..regs` loop.) A position register gets back only a
    // subject position (OV1): the record saved it so (`rec_typed`).
    let mut r: usize = 0;
    while r < regs
        invariant
            m.window(),
            m.state.mark == a.state.mark,
            m.same_run(old(m)),
            m.state.ext@ == parked,
            a == *old(m) && rl == returned@ && rl == rec_list(*a.prog, rec.returns) && restore_fix(&a, base, rl, rb, e0, scratch, slots, regs, n, t),
            saved == base + SAVED && saved_regs == saved + slots,
            agree(e0, parked, scratch as int) && parked.len() == scratch + 2 * rl.len(),
            forall|j: int| scratch <= j < parked.len() ==> slot_within(opt_spec(#[trigger] parked[j]), n),
            forall|k2: int, j2: int|
                0 <= k2 < rl.len() && 0 <= j2 < 2 ==> #[trigger] parked_ok(parked, scratch as int, a.state.slots@, rl, k2, j2),
            m.state.recursion == old(m).state.recursion,
            m.state.slots@.len() == slots,
            m.state.regs@.len() == regs,
            m.whole@.len() == n,
            m.pos_regs@ == t,
            m.snaps_kept(&a),
            m.state.start == a.state.start && m.state.innermost@ == a.state.innermost@,
            m.in_scs == a.in_scs && m.input == a.input && m.pos == a.pos,
            m.state.trail@.len() <= a.state.trail@.len() + 1 + slots + r,
            r <= regs,
            m.config().slots == saved_slots_of(e0, base as int, slots as nat),
            forall|q: int| 0 <= q < regs ==> #[trigger] m.config().regs[q] == if q < r {
                saved_regs_of(e0, base as int, slots as nat, regs as nat)[q]
            } else {
                a.config().regs[q]
            },
        decreases regs - r,
    {
        proof {
            reveal(restored);
        }
        let v = word(&m.state.ext, saved_regs + r)?;
        proof {
            assert(parked[saved_regs + r] == e0[saved_regs + r]);
            assert((saved_regs + r) - (base + SAVED + slots) == r);
        }
        let ghost pre = *m;
        if m.reg(r)? != v {
            proof {
                lemma_core_trail(&a, &*m);
                lemma_hit_mono(&a, &*m, spec_size_of::<Undo>() as int, rb);
            }
            m.set_reg(r, v)?;
            proof {
                reveal(Machine::wrote);
                lemma_wrote_snaps(&pre, &*m);
                lemma_snaps_kept_chain(&a, &pre, &*m);
            }
        }
        proof {
            let sg = saved_regs_of(e0, base as int, slots as nat, regs as nat);
            assert(m.config().regs =~= pre.config().regs.update(r as int, sg[r as int]));
            lemma_prefix_step(m.config().regs, pre.config().regs, sg, a.config().regs, r as int);
            assert(m.config().slots =~= pre.config().slots);
        }
        r += 1;
    }
    proof {
        assert(m.config().regs =~= saved_regs_of(e0, base as int, slots as nat, regs as nat));
    }
    restore_back(m, rec, returned, scratch, Ghost(a), Ghost(base), Ghost(rb), Ghost(parked))
}

/// [`restore`]'s last part, from `a` where it began: puts back the
/// returned groups' values parked above the record, drops them, and
/// restores `capture_last`. A prover of its own (VS-callout), so that
/// `restore`'s stays within its share.
#[inline(always)]
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
fn restore_back<'a, 's, U: CodeUnit>(
    m: &mut Machine<'a, 's, U>,
    rec: &Record,
    returned: &[u32],
    scratch: usize,
    Ghost(a): Ghost<Machine<'a, 's, U>>,
    Ghost(base): Ghost<usize>,
    Ghost(rb): Ghost<int>,
    Ghost(parked): Ghost<Seq<usize>>,
) -> (r: Result<(), i32>)
    requires
        old(m).window(),
        old(m).state.mark == a.state.mark,
        old(m).same_run(&a),
        old(m).state.ext@ == parked,
        returned@ == rec_list(*a.prog, rec.returns),
        restore_fix(
            &a,
            base,
            returned@,
            rb,
            a.state.ext@,
            scratch,
            a.state.slots@.len() as usize,
            a.state.regs@.len() as usize,
            a.whole@.len() as int,
            a.pos_regs@,
        ),
        parked.len() == scratch + 2 * returned@.len(),
        agree(a.state.ext@, parked, scratch as int),
        forall|j: int| scratch <= j < parked.len() ==> slot_within(opt_spec(#[trigger] parked[j]), a.whole@.len() as int),
        forall|k2: int, j2: int|
            0 <= k2 < returned@.len() && 0 <= j2 < 2 ==> #[trigger] parked_ok(parked, scratch as int, a.state.slots@, returned@, k2, j2),
        old(m).state.recursion == a.state.recursion,
        old(m).state.slots@.len() == a.state.slots@.len(),
        old(m).state.regs@.len() == a.state.regs@.len(),
        old(m).whole@.len() == a.whole@.len(),
        old(m).snaps_kept(&a),
        old(m).state.start == a.state.start && old(m).state.innermost@ == a.state.innermost@,
        old(m).in_scs == a.in_scs && old(m).input == a.input && old(m).pos == a.pos,
        old(m).config().slots == saved_slots_of(a.state.ext@, base as int, a.state.slots@.len()),
        old(m).config().regs == saved_regs_of(a.state.ext@, base as int, a.state.slots@.len(), a.state.regs@.len()),
        old(m).state.trail@.len() <= a.state.trail@.len() + 1 + a.state.slots@.len() + a.state.regs@.len(),
    ensures
        r is Ok ==> final(m).same_run(&a),
        r is Ok ==> final(m).same_ext(&a),
        restored(&a, final(m), r, base, returned@),
{
    proof {
        reveal(restored);
    }
    let ghost rl = returned@;
    let ghost e0 = a.state.ext@;
    let ghost slots = a.state.slots@.len() as usize;
    let ghost regs = a.state.regs@.len() as usize;
    let ghost n = a.whole@.len() as int;
    let ghost t = a.pos_regs@;
    let ghost sv = saved_slots_of(e0, base as int, slots as nat);
    let ghost cur = a.config().slots;
    proof {
        assert(back_slots(sv, cur, rl, 0, 0) =~= sv) by {
            assert(rl.subrange(0, 0) =~= Seq::<u32>::empty());
        }
    }
    let mut at = scratch;
    // (A `for &g in returned` loop, over `for slot in [s, s + 1]`.)
    let mut k: usize = 0;
    while k < returned.len()
        invariant
            m.window(),
            m.state.mark == a.state.mark,
            m.same_run(&a),
            m.state.ext@ == parked,
            rl == returned@ && rl == rec_list(*a.prog, rec.returns) && restore_fix(&a, base, rl, rb, e0, scratch, slots, regs, n, t),
            parked.len() == scratch + 2 * rl.len(),
            forall|j: int| scratch <= j < parked.len() ==> slot_within(opt_spec(#[trigger] parked[j]), n),
            forall|k2: int, j2: int|
                0 <= k2 < rl.len() && 0 <= j2 < 2 ==> #[trigger] parked_ok(parked, scratch as int, a.state.slots@, rl, k2, j2),
            sv == saved_slots_of(e0, base as int, slots as nat) && cur == a.config().slots,
            scratch <= at,
            m.state.recursion == old(m).state.recursion,
            m.state.slots@.len() == slots,
            m.state.regs@.len() == regs,
            m.whole@.len() == n,
            m.snaps_kept(&a),
            m.state.start == a.state.start && m.state.innermost@ == a.state.innermost@,
            m.in_scs == a.in_scs && m.input == a.input && m.pos == a.pos,
            m.config().regs == saved_regs_of(e0, base as int, slots as nat, regs as nat),
            at == scratch + 2 * k,
            k <= returned@.len(),
            m.state.trail@.len() <= a.state.trail@.len() + 1 + slots + regs + 2 * k,
            m.config().slots == back_slots(sv, cur, rl, k as int, 0),
        decreases returned@.len() - k,
    {
        proof {
            reveal(restored);
        }
        let g = returned[k];
        let s = idx(g)?.checked_mul(2).ok_or(INTERNAL)?;
        let pair = [s, s.checked_add(1).ok_or(INTERNAL)?];
        let mut j: usize = 0;
        while j < 2
            invariant
                m.window(),
                m.state.mark == a.state.mark,
                m.same_run(&a),
                m.state.ext@ == parked,
                rl == returned@ && rl == rec_list(*a.prog, rec.returns) && restore_fix(&a, base, rl, rb, e0, scratch, slots, regs, n, t),
                parked.len() == scratch + 2 * rl.len(),
                forall|j: int| scratch <= j < parked.len() ==> slot_within(opt_spec(#[trigger] parked[j]), n),
                forall|k2: int, j2: int|
                    0 <= k2 < rl.len() && 0 <= j2 < 2 ==> #[trigger] parked_ok(parked, scratch as int, a.state.slots@, rl, k2, j2),
                sv == saved_slots_of(e0, base as int, slots as nat) && cur == a.config().slots,
                scratch <= at,
                m.state.recursion == old(m).state.recursion,
                m.state.slots@.len() == slots,
                m.state.regs@.len() == regs,
                m.whole@.len() == n,
                m.snaps_kept(&a),
                m.state.start == a.state.start && m.state.innermost@ == a.state.innermost@,
                m.in_scs == a.in_scs && m.input == a.input && m.pos == a.pos,
                m.config().regs == saved_regs_of(e0, base as int, slots as nat, regs as nat),
                at == scratch + 2 * k + j,
                j <= 2,
                k < returned@.len(),
                pair@[0] == 2 * rl[k as int] && pair@[1] == 2 * rl[k as int] + 1,
                m.state.trail@.len() <= a.state.trail@.len() + 1 + slots + regs + 2 * k + j,
                m.config().slots == back_slots(sv, cur, rl, k as int, j as int),
            decreases 2 - j,
        {
            proof {
                reveal(restored);
            }
            // A parked value: a slot, unset or inside the subject.
            let v = opt(word(&m.state.ext, at)?);
            proof {
                assert(parked_ok(parked, scratch as int, a.state.slots@, rl, k as int, j as int));
                assert(pair@[j as int] == 2 * rl[k as int] + j);
            }
            at = at.checked_add(1).ok_or(INTERNAL)?;
            let ghost pre = *m;
            if m.slot(pair[j])? != v {
                proof {
                    lemma_core_trail(&a, &*m);
                    lemma_hit_mono(&a, &*m, spec_size_of::<Undo>() as int, rb);
                }
                m.set_slot(pair[j], v)?;
                proof {
                    reveal(Machine::wrote);
                    lemma_wrote_snaps(&pre, &*m);
                    lemma_snaps_kept_chain(&a, &pre, &*m);
                }
            }
            proof {
                let q0 = 2 * rl[k as int] + j;
                assert(m.config().regs =~= pre.config().regs);
                assert(m.config().slots =~= pre.config().slots.update(q0, cur[q0]));
                lemma_back_step(sv, cur, rl, k as int, j as int, pre.config().slots, m.config().slots);
            }
            j += 1;
        }
        proof {
            lemma_back_next(sv, cur, rl, k as int, m.config().slots);
        }
        k += 1;
    }
    let ghost mt = *m;
    let ghost was = m.state.ext@.len();
    m.state.ext.truncate(scratch);
    proof {
        lemma_mul_le(m.state.ext@.len() as int, was as int, vstd::layout::size_of::<usize>() as int);
        assert(m.state.ext@ =~= e0);
    }
    m.state.capture_last = rec.capture_last;
    proof {
        lemma_snaps_same(&mt, &*m);
        lemma_snaps_kept_chain(&a, &mt, &*m);
        lemma_core_trail(&a, &*m);
        assert(rl.subrange(0, rl.len() as int) =~= rl);
        assert(m.config().slots =~= ret_slots(sv, cur, rl)) by {
            assert forall|q: int| 0 <= q < slots implies #[trigger] m.config().slots[q] == ret_slots(sv, cur, rl)[q] by {
                assert(m.config().slots[q] == mt.config().slots[q]);
            }
        }
        assert(m.config().regs =~= mt.config().regs);
    }
    Ok(())
}

/// `restore` parks the `j`th slot of the `k`th group of the return list.
proof fn lemma_park_step(
    e: Seq<usize>,
    e2: Seq<usize>,
    scratch: int,
    slots: Seq<Option<usize>>,
    rl: Seq<u32>,
    k: int,
    j: int,
    word: usize,
)
    requires
        e2 == e.push(word),
        e.len() == scratch + 2 * k + j,
        0 <= j < 2,
        0 <= k < rl.len(),
        2 * rl[k] + j < slots.len(),
        opt_spec(word) == slots[2 * rl[k] + j],
        forall|k2: int, j2: int|
            (0 <= k2 < k && 0 <= j2 < 2) || (k2 == k && 0 <= j2 < j) ==> #[trigger] parked_ok(e, scratch, slots, rl, k2, j2),
    ensures
        forall|k2: int, j2: int|
            (0 <= k2 < k && 0 <= j2 < 2) || (k2 == k && 0 <= j2 < j + 1) ==> #[trigger] parked_ok(e2, scratch, slots, rl, k2, j2),
{
    assert forall|k2: int, j2: int| (0 <= k2 < k && 0 <= j2 < 2) || (k2 == k && 0 <= j2 < j + 1) implies #[trigger] parked_ok(
        e2,
        scratch,
        slots,
        rl,
        k2,
        j2,
    ) by {
        if k2 == k && j2 == j {
            assert(e2[scratch + 2 * k2 + j2] == word);
        } else {
            assert(parked_ok(e, scratch, slots, rl, k2, j2));
            assert(e2[scratch + 2 * k2 + j2] == e[scratch + 2 * k2 + j2]);
        }
    }
}

/// One more of `src`'s values written over `orig` at the front.
proof fn lemma_prefix_step<T>(new: Seq<T>, old: Seq<T>, src: Seq<T>, orig: Seq<T>, i: int)
    requires
        0 <= i < old.len(),
        forall|q: int| 0 <= q < old.len() ==> #[trigger] old[q] == if q < i {
            src[q]
        } else {
            orig[q]
        },
        new == old.update(i, src[i]),
    ensures
        forall|q: int| 0 <= q < new.len() ==> #[trigger] new[q] == if q < i + 1 {
            src[q]
        } else {
            orig[q]
        },
{
    assert forall|q: int| 0 <= q < new.len() implies #[trigger] new[q] == if q < i + 1 {
        src[q]
    } else {
        orig[q]
    } by {
        if q != i {
            assert(new[q] == old[q]);
        }
    }
}

/// `restore` puts back the `j`th slot of the `k`th group of the return
/// list: the slots it holds are [`back_slots`] one slot on.
proof fn lemma_back_step(
    sv: Seq<Option<int>>,
    cur: Seq<Option<int>>,
    rl: Seq<u32>,
    k: int,
    j: int,
    before: Seq<Option<int>>,
    after: Seq<Option<int>>,
)
    requires
        0 <= k < rl.len(),
        0 <= j < 2,
        before == back_slots(sv, cur, rl, k, j),
        0 <= 2 * rl[k] + j < before.len(),
        after == before.update(2 * rl[k] + j, cur[2 * rl[k] + j]),
    ensures
        after == back_slots(sv, cur, rl, k, j + 1),
{
    let q0 = 2 * rl[k] + j;
    assert forall|q: int| 0 <= q < after.len() implies #[trigger] after[q] == back_slots(sv, cur, rl, k, j + 1)[q] by {
        if q != q0 {
            assert(put_back(rl, k, j + 1, q) == put_back(rl, k, j, q));
        } else {
            assert(q / 2 == rl[k] && q % 2 == j);
        }
    }
    assert(after =~= back_slots(sv, cur, rl, k, j + 1));
}

/// Both slots of the `k`th group put back: the next group's turn.
proof fn lemma_back_next(sv: Seq<Option<int>>, cur: Seq<Option<int>>, rl: Seq<u32>, k: int, s: Seq<Option<int>>)
    requires
        0 <= k < rl.len(),
        s == back_slots(sv, cur, rl, k, 2),
    ensures
        s == back_slots(sv, cur, rl, k + 1, 0),
{
    assert forall|q: int| 0 <= q < s.len() implies #[trigger] s[q] == back_slots(sv, cur, rl, k + 1, 0)[q] by {
        lemma_in_list_step(rl, k, q / 2);
        assert(put_back(rl, k + 1, 0, q) == put_back(rl, k, 2, q));
    }
    assert(s =~= back_slots(sv, cur, rl, k + 1, 0));
}

/// One more group of a return list.
proof fn lemma_in_list_step(list: Seq<u32>, k: int, x: int)
    requires
        0 <= k < list.len(),
    ensures
        in_list(list.subrange(0, k + 1), x) == (in_list(list.subrange(0, k), x) || list[k] as int == x),
{
    let a = list.subrange(0, k);
    let b = list.subrange(0, k + 1);
    if in_list(b, x) {
        let i = choose|i: int| 0 <= i < b.len() && b[i] as int == x;
        if i < k {
            assert(a[i] == b[i]);
        }
    }
    if in_list(a, x) {
        let i = choose|i: int| 0 <= i < a.len() && a[i] as int == x;
        assert(b[i] == a[i]);
    }
    if list[k] as int == x {
        assert(b[k] == list[k]);
    }
}

/// Evaluates a condition other than an assertion. A condition on the
/// capture state answers as the state model's `spec::cond_holds_c` says
/// (VS-cond); a recursion condition reads the recursion register and the
/// innermost record's group (VS-cond-R, [`rec_group_word`]); an error is
/// none of the limits'.
fn condition<U>(prog: &Program<U>, state: &MatchState, cond: Condition) -> (r: Result<bool, i32>)
    ensures
        (cond is Group || cond is GroupList) ==> (r matches Ok(b) ==> cond_holds_c(*prog, state.slots@, cond) == Some(b)),
        r matches Err(e) ==> !limit_code(e),
        // VS-cond-R: the recursion conditions.
        cond is Recursion ==> (r matches Ok(b) ==> b == state.recursion is Some),
        cond matches Condition::RecursionGroup(g) ==> (r matches Ok(b) ==> b == (rec_group_word(state) == Some(g as int))),
        cond matches Condition::RecursionList(l) ==> (r matches Ok(b) ==> match rec_group_word(state) {
            None => !b,
            Some(x) => (l as int) < prog.lists@.len() && b == in_list(prog.lists@[l as int]@, x),
        }),
{
    let list = |l: u32| -> (r: Result<&[u32], i32>)
        ensures
            r matches Ok(s) ==> (l as int) < prog.lists@.len() && s@ == prog.lists@[l as int]@,
            r matches Err(e) ==> !limit_code(e),
        {
            let list = prog.lists.get(idx(l)?).ok_or(INTERNAL)?;
            Ok(list.as_slice())
        };
    Ok(match cond {
        Condition::Group(g) => group_set(state, g)?,
        Condition::GroupList(l) => {
            let gs = list(l)?;
            let ghost s = state.slots@;
            let mut set = false;
            let mut k: usize = 0;
            while k < gs.len()
                invariant_except_break
                    (l as int) < prog.lists@.len(),
                    gs@ == prog.lists@[l as int]@,
                    k <= gs@.len(),
                    s == state.slots@,
                    !set,
                    group_any_c(s, gs@, 0) == group_any_c(s, gs@, k as int),
                ensures
                    set ==> group_any_c(s, gs@, 0) == Some(true),
                    !set ==> group_any_c(s, gs@, 0) == Some(false),
                decreases gs@.len() - k,
            {
                let Some(&g) = gs.get(k) else {
                    break;
                };
                if group_set(state, g)? {
                    set = true;
                    break;
                }
                k += 1;
            }
            set
        },
        Condition::Recursion => state.recursion.is_some(),
        Condition::RecursionGroup(g) => innermost_group(state)? == Some(g),
        Condition::RecursionList(l) => match innermost_group(state)? {
            Some(g) => list(l)?.contains(&g),
            None => false,
        },
    })
}

/// True if group `g` has been captured.
#[inline]
fn group_set(state: &MatchState, g: u32) -> (r: Result<bool, i32>)
    ensures
        r matches Ok(b) ==> group_set_c(state.slots@, g as int) == Some(b),
        r matches Err(e) ==> !limit_code(e),
{
    let s = idx(g)?.checked_mul(2).ok_or(INTERNAL)?;
    Ok(slot(state, s)?.is_some() && slot(state, s.checked_add(1).ok_or(INTERNAL)?)?.is_some())
}

/// Capture slot `i` (`Machine::slot`).
#[inline]
fn slot(state: &MatchState, i: usize) -> (r: Result<Option<usize>, i32>)
    ensures
        r matches Ok(x) ==> i < state.slots@.len() && x == state.slots@[i as int],
        r matches Err(e) ==> !limit_code(e),
{
    state.slots.get(i).copied().ok_or(INTERNAL)
}

/// `PCRE2_ERROR_RECURSELOOP` if `same`, the innermost active recursion
/// into the group being called, started at `pos` and the furthest
/// position used ([`MatchState::last_used`](super::stack::MatchState)) has
/// not moved since, as upstream.
#[inline]
fn check_loop(state: &MatchState, same: Option<usize>, pos: usize) -> (r: Result<(), i32>)
    ensures
        r matches Err(e) ==> !limit_code(e),
{
    if let Some(base) = same {
        // Only the two words the check compares (#1876).
        let (call_pos, last_used) = record_loop(&state.ext, base)?;
        if call_pos == pos && last_used == state.last_used {
            return Err(codes::ERROR_RECURSELOOP);
        }
    }
    Ok(())
}

/// The group word of the innermost active recursion's record (VS-cond-R):
/// `None` with no recursion active, and `None` where the record is not
/// there.
pub(crate) open spec fn rec_group_word(state: &MatchState) -> Option<int> {
    match state.recursion {
        Some(base) => if base + GROUP < state.ext@.len() {
            Some(state.ext@[base + GROUP] as int)
        } else {
            None
        },
        None => None,
    }
}

/// The group of the innermost active recursion.
#[inline]
fn innermost_group(state: &MatchState) -> (r: Result<Option<u32>, i32>)
    ensures
        r matches Ok(x) ==> (x is Some) == (state.recursion is Some) && match x {
            Some(g) => rec_group_word(state) == Some(g as int),
            None => true,
        },
        r matches Err(e) ==> !limit_code(e),
{
    match state.recursion {
        Some(base) => Ok(Some(record(&state.ext, base)?.group)),
        None => Ok(None),
    }
}

/// Reads the fixed part of the call record at `base` in `ext`. A record's
/// parent is always below it, so walking parents ends.
#[inline]
fn record(ext: &[usize], base: usize) -> (r: Result<Record, i32>)
    ensures
        r matches Ok(rec) ==> base + PREV_SAME < ext@.len() && rec.group as int == ext@[base + GROUP] as int
            && rec.return_pc == ext@[base + RETURN_PC],
        r matches Ok(rec) ==> (rec.parent matches Some(p) ==> p < base),
        r matches Ok(rec) ==> base + PARENT < ext@.len() && rec.parent == opt_spec(ext@[base + PARENT]),
        r matches Ok(rec) ==> rec.returns == opt_spec(ext@[base + RETURNS]) && rec.prev_same == opt_spec(ext@[base + PREV_SAME]),
        r matches Err(e) ==> !limit_code(e),
{
    let parent = opt(word(ext, base.checked_add(PARENT).ok_or(INTERNAL)?)?);
    if parent.is_some_and(
        |p: usize| -> (b: bool)
            ensures
                b == (p >= base),
            { p >= base },
    ) {
        return Err(INTERNAL);
    }
    Ok(Record {
        group: u32::try_from(word(ext, base.checked_add(GROUP).ok_or(INTERNAL)?)?).map_err(
            |_| -> (e: i32) ensures e == INTERNAL { INTERNAL },
        )?,
        return_pc: word(ext, base.checked_add(RETURN_PC).ok_or(INTERNAL)?)?,
        parent,
        returns: opt(word(ext, base.checked_add(RETURNS).ok_or(INTERNAL)?)?),
        capture_last: u32::try_from(word(ext, base.checked_add(CAPTURE_LAST).ok_or(INTERNAL)?)?).map_err(
            |_| -> (e: i32) ensures e == INTERNAL { INTERNAL },
        )?,
        prev_same: opt(word(ext, base.checked_add(PREV_SAME).ok_or(INTERNAL)?)?),
    })
}

/// What backtracking reads of the call record at `base` in `ext`: its
/// group, parent and previous recursion into the same group, as
/// [`record`] reads them, with one bound check (#1876).
#[inline]
fn record_back(ext: &[usize], base: usize) -> (r: Result<BackRecord, i32>)
    ensures
        r matches Ok(rec) ==> base + PREV_SAME < ext@.len() && rec.group as int == ext@[base + GROUP] as int,
        r matches Ok(rec) ==> (rec.parent matches Some(p) ==> p < base),
        r matches Ok(rec) ==> base + PARENT < ext@.len() && rec.parent == opt_spec(ext@[base + PARENT]),
        r matches Ok(rec) ==> rec.prev_same == opt_spec(ext@[base + PREV_SAME]),
        r matches Err(e) ==> !limit_code(e),
{
    let last = base.checked_add(PREV_SAME).ok_or(INTERNAL)?;
    if last >= ext.len() {
        return Err(INTERNAL);
    }
    let parent = opt(ext[base + PARENT]);
    if parent.is_some_and(
        |p: usize| -> (b: bool)
            ensures
                b == (p >= base),
            { p >= base },
    ) {
        return Err(INTERNAL);
    }
    Ok(BackRecord {
        group: u32::try_from(ext[base + GROUP]).map_err(
            |_| -> (e: i32) ensures e == INTERNAL { INTERNAL },
        )?,
        parent,
        prev_same: opt(ext[last]),
    })
}

/// The call position and the furthest position used of the call record at
/// `base` in `ext`, as [`record`] reads them, with one bound check
/// (#1876).
#[inline]
fn record_loop(ext: &[usize], base: usize) -> (r: Result<(usize, usize), i32>)
    ensures
        r matches Ok((call_pos, last_used)) ==> base + PREV_SAME < ext@.len()
            && call_pos == ext@[base + CALL_POS] && last_used == ext@[base + LAST_USED],
        r matches Err(e) ==> !limit_code(e),
{
    let last = base.checked_add(PREV_SAME).ok_or(INTERNAL)?;
    if last >= ext.len() {
        return Err(INTERNAL);
    }
    Ok((ext[base + CALL_POS], ext[base + LAST_USED]))
}

/// One ext-stack word.
#[inline]
fn word(ext: &[usize], i: usize) -> (r: Result<usize, i32>)
    ensures
        r matches Ok(w) ==> i < ext@.len() && w == ext@[i as int],
        r matches Err(e) ==> !limit_code(e),
{
    ext.get(i).copied().ok_or(INTERNAL)
}

/// A slot value as a record word.
fn encode(v: Option<usize>) -> (r: Result<usize, i32>)
    ensures
        r matches Ok(w) ==> opt_spec(w) == v,
        r is Err <==> v == Some(NONE),
        r matches Err(e) ==> !limit_code(e),
{
    match v {
        None => Ok(NONE),
        Some(NONE) => Err(INTERNAL),
        Some(p) => Ok(p),
    }
}

/// [`opt`], for specifications.
pub(crate) open spec fn opt_spec(w: usize) -> Option<usize> {
    if w != NONE {
        Some(w)
    } else {
        None
    }
}

/// A record word as an optional value.
fn opt(w: usize) -> (r: Option<usize>)
    ensures
        r == opt_spec(w),
{
    (w != NONE).then_some(w)
}

/// A `u32` operand as an index.
fn idx(v: u32) -> (r: Result<usize, i32>)
    ensures
        r matches Ok(i) ==> i == v,
        r matches Err(e) ==> !limit_code(e),
{
    usize::try_from(v).map_err(|_| INTERNAL)
}

} // verus!
