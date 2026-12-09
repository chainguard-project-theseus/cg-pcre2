//! The IR's meaning as a specification (JS3, JS4): [`ir_search`] is what
//! [`interpret`](super::interpret) computes, stated over the program's
//! views, so that the native code's checker (JS3, `check`) and the
//! lowering (JS4) prove against one object.
//!
//! A search is a sequence of turns ([`ir_turn`]), each of which skips the
//! block's run, then either ends at the subject's end (the block's `end`
//! record) or takes one unit: the block's `record`, then the unit's edge
//! (`Stop`; a `wins` edge after a record; a look that fails; or `save`
//! and the next block, one unit on). Every turn that goes on consumes a
//! unit, so `len - at + 1` turns always suffice ([`ir_search`]).

// `IrState` is ghost: it exists only in proofs.
#![allow(missing_debug_implementations)]

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::{Block, Edge, Program, Record};
#[cfg(verus_keep_ghost)]
use crate::linear::onepass::{looks_spec, record_spec, save_spec};

verus! {

/// The edge of the first arm from `i` on that lists `c`, else the
/// default (as `Block::edge`).
pub(crate) open spec fn edge_from(b: Block, c: u8, i: int) -> Edge
    decreases b.arms@.len() - i,
{
    if i >= b.arms@.len() || i < 0 {
        b.default
    } else if b.arms@[i].0@.contains(c) {
        b.arms@[i].1
    } else {
        edge_from(b, c, i + 1)
    }
}

/// The edge class `c` takes from block `b`.
pub(crate) open spec fn edge_spec(b: Block, c: u8) -> Edge {
    edge_from(b, c, 0)
}

/// The class of the unit at `pos`.
pub(crate) open spec fn class_at(p: Program, s: Seq<u8>, pos: int) -> u8 {
    p.classes@[s[pos] as int]
}

/// Where block `b`'s run, from `pos`, ends: the first position at or past
/// `pos` whose unit's class is not in the run, or the subject's end.
pub(crate) open spec fn run_end(p: Program, b: Block, s: Seq<u8>, pos: int) -> int
    decreases s.len() - pos,
{
    if pos < 0 || pos >= s.len() || !b.run@.contains(class_at(p, s, pos)) {
        pos
    } else {
        run_end(p, b, s, pos + 1)
    }
}

/// The IR's state between turns: block `b` at `pos`, the path's slots,
/// the last match's end and the output slots.
// Only proofs construct it; the build erases ghost code.
#[allow(dead_code)]
pub(crate) ghost struct IrState {
    pub(crate) b: int,
    pub(crate) pos: int,
    pub(crate) path: Seq<usize>,
    pub(crate) found: Option<usize>,
    pub(crate) out: Seq<usize>,
}

/// The record `r` at `pos`, when its looks hold: the output slots and the
/// match, and whether it recorded.
pub(crate) open spec fn take_record(p: Program, s: Seq<u8>, st: IrState, r: Option<Record>, pos: int) -> (Option<usize>, Seq<usize>, bool) {
    match r {
        Some(r) => if looks_spec(r.looks, s, pos, p.newline) {
            (Some(pos as usize), record_spec(st.path, p.slots as int, r.saves, pos as usize, st.out), true)
        } else {
            (st.found, st.out, false)
        },
        None => (st.found, st.out, false),
    }
}

/// One turn of the search from `st` (as one round of `interpret`'s loop).
pub(crate) open spec fn ir_turn(p: Program, s: Seq<u8>, st: IrState) -> Result<IrState, (Option<usize>, Seq<usize>)> {
    let len = s.len() as int;
    let blk = p.blocks@[st.b];
    let pos = run_end(p, blk, s, st.pos);
    if pos >= len {
        let (found, out, _) = take_record(p, s, st, blk.end, len);
        Err((found, out))
    } else {
        let (found, out, recorded) = take_record(p, s, st, blk.record, pos);
        match edge_spec(blk, class_at(p, s, pos)) {
            Edge::Stop => Err((found, out)),
            Edge::Go { looks, saves, wins, to } => if wins && recorded {
                Err((found, out))
            } else if looks != 0 && !looks_spec(looks, s, pos, p.newline) {
                Err((found, out))
            } else {
                Ok(IrState { b: to as int, pos: pos + 1, path: save_spec(st.path, saves, pos as usize), found, out })
            },
        }
    }
}

/// `fuel` turns of the search from `st`: its end and output slots, or
/// `None` when the fuel runs out first.
pub(crate) open spec fn ir_run(p: Program, s: Seq<u8>, st: IrState, fuel: nat) -> Option<(Option<usize>, Seq<usize>)>
    decreases fuel,
{
    if fuel == 0 {
        None
    } else {
        match ir_turn(p, s, st) {
            Err((found, out)) => Some((found, out)),
            Ok(next) => ir_run(p, s, next, (fuel - 1) as nat),
        }
    }
}

/// The search's start: block `start` at `at`, the path and the output all
/// unset (`usize::MAX`), no match yet.
pub(crate) open spec fn ir_start(p: Program, at: int, out: Seq<usize>) -> IrState {
    IrState { b: p.start as int, pos: at, path: Seq::new(p.width_spec() as nat, |j: int| usize::MAX), found: None, out }
}

/// The IR's search anchored at `at` in `s`, with the output slots `out` on
/// entry: the match's end and the output slots. `len - at + 1` turns
/// always suffice, since each turn that goes on consumes a unit.
pub(crate) open spec fn ir_search(p: Program, s: Seq<u8>, at: int, out: Seq<usize>) -> Option<(Option<usize>, Seq<usize>)> {
    ir_run(p, s, ir_start(p, at, out), (s.len() - at + 1) as nat)
}

/// A run ends at or after where it starts, and at most at the end.
pub(crate) proof fn lemma_run_end(p: Program, b: Block, s: Seq<u8>, pos: int)
    requires
        0 <= pos <= s.len(),
    ensures
        pos <= run_end(p, b, s, pos) <= s.len(),
    decreases s.len() - pos,
{
    if pos < s.len() && b.run@.contains(class_at(p, s, pos)) {
        lemma_run_end(p, b, s, pos + 1);
    }
}

/// More fuel than a search needs changes nothing.
pub(crate) proof fn lemma_fuel_mono(p: Program, s: Seq<u8>, st: IrState, f: nat, g: nat)
    requires
        ir_run(p, s, st, f) is Some,
        f <= g,
    ensures
        ir_run(p, s, st, g) == ir_run(p, s, st, f),
    decreases f,
{
    if let Ok(next) = ir_turn(p, s, st) {
        lemma_fuel_mono(p, s, next, (f - 1) as nat, (g - 1) as nat);
    }
}

/// A search from a block of the program at a position in the subject ends
/// within `len - pos + 1` turns.
pub(crate) proof fn lemma_fuel_enough(p: Program, s: Seq<u8>, st: IrState)
    requires
        p.wf(),
        0 <= st.b < p.blocks@.len(),
        0 <= st.pos <= s.len(),
    ensures
        ir_run(p, s, st, (s.len() - st.pos + 1) as nat) is Some,
    decreases s.len() - st.pos,
{
    let blk = p.blocks@[st.b];
    lemma_run_end(p, blk, s, st.pos);
    lemma_edge_wf(blk, class_at(p, s, run_end(p, blk, s, st.pos)), 0, p.blocks@.len() as int);
    assert(super::block_wf(p.blocks@[st.b], p.blocks@.len() as int));
    if let Ok(next) = ir_turn(p, s, st) {
        lemma_fuel_enough(p, s, next);
        lemma_fuel_mono(p, s, next, (s.len() - next.pos + 1) as nat, (s.len() - st.pos) as nat);
    }
}

/// The edge a class takes names a block, in a well formed block.
pub(crate) proof fn lemma_edge_wf(b: Block, c: u8, i: int, n: int)
    requires
        super::block_wf(b, n),
    ensures
        super::edge_wf(edge_from(b, c, i), n),
    decreases b.arms@.len() - i,
{
    if 0 <= i < b.arms@.len() && !b.arms@[i].0@.contains(c) {
        lemma_edge_wf(b, c, i + 1, n);
    }
}

} // verus!
