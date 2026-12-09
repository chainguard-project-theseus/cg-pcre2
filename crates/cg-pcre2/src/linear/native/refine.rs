//! The lowering's refinement (JS4): a lowered table's program searches as
//! the table does. [`lemma_lowered_search`] proves the program's meaning
//! ([`spec::ir_search`]) is the table's search ([`OnePass::steps`], which
//! `OnePass::search` computes) for every subject and start, so the native
//! code's checker, which proves the code answers as `ir_search` (JS3),
//! composes with OP1's proof that the table answers as its NFA.
//!
//! The program skips a run's units without a step each, where the table
//! takes each one ([`lemma_skip`]): a run's units come back to the state
//! with no effect, and the state's match, if it records one there, has no
//! looks, so the last record wins whichever positions were recorded at.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::onepass::MAX_STATES;
#[cfg(verus_keep_ghost)]
use super::onepass::{
    self, DEAD, LOOK_END, OnePass, looks_spec, record_spec, save_spec, unset_slots,
};
#[cfg(verus_keep_ghost)]
use super::{
    Edge, Program, Record, block_ok, dense, dense_block_ok, dense_edge_spec, dense_end, lowers,
    lowers_dense, spec, trans_edge, unit_entry_ok,
};

verus! {

/// No look holds trivially.
proof fn lemma_no_looks(s: Seq<u8>, at: int, newline: u8)
    ensures
        looks_spec(0, s, at, newline),
{
    assert(forall|x: u8| #[trigger] (0u8 & x) == 0u8) by (bit_vector);
}

/// No save leaves the path as it was.
proof fn lemma_no_saves(path: Seq<usize>, at: usize)
    requires
        path.len() <= 32,
    ensures
        save_spec(path, 0, at) == path,
{
    assert(forall|j: u32| #[trigger] ((0u32 >> j) & 1u32) == 0u32) by (bit_vector);
    assert(save_spec(path, 0, at) =~= path);
}

/// A record over another keeps only the slots past `n` of the first.
proof fn lemma_record_twice(path: Seq<usize>, n: int, mask: u32, a1: usize, a2: usize, out: Seq<usize>)
    requires
        out.len() <= 32,
    ensures
        record_spec(path, n, mask, a2, record_spec(path, n, mask, a1, out)) == record_spec(path, n, mask, a2, out),
{
    assert(record_spec(path, n, mask, a2, record_spec(path, n, mask, a1, out)) =~= record_spec(path, n, mask, a2, out));
}

/// The dead state's search ends with what it was given.
proof fn lemma_dead(op: OnePass, s: Seq<u8>, at: int, path: Seq<usize>, found: Option<usize>, out: Seq<usize>)
    requires
        op.accept@.len() > 0,
        op.accept@[DEAD as int] is None,
    ensures
        op.steps(s, DEAD as int, at, path, found, out) == (found, out),
{
}

/// A state with a run that records before the end records with no looks
/// (`OnePass::run_wf`).
proof fn lemma_run_looks(op: OnePass, b: int)
    requires
        op.wf(),
        0 <= b < op.accept@.len(),
        op.runs@[b] is Some,
        op.records(b),
    ensures
        op.accept@[b]->Some_0.looks == 0,
{
    assert(op.run_wf(b));
}

/// What the table's search has recorded after a run from `pos` to `q`:
/// the match at `q - 1`, if the state records and the run took a unit.
pub(crate) open spec fn skipped(op: OnePass, b: int, pos: int, q: int, path: Seq<usize>, found: Option<usize>, out: Seq<usize>) -> (
    Option<usize>,
    Seq<usize>,
) {
    if q > pos && op.records(b) {
        (Some((q - 1) as usize), record_spec(path, op.slots as int, op.accept@[b]->Some_0.slots, (q - 1) as usize, out))
    } else {
        (found, out)
    }
}

/// The table's search over block `b`'s run from `pos` is its search from
/// where the run ends, with what the run's units recorded.
proof fn lemma_skip(op: OnePass, p: Program, s: Seq<u8>, b: int, pos: int, path: Seq<usize>, found: Option<usize>, out: Seq<usize>)
    requires
        op.wf(),
        lowers(op, p),
        1 <= b < p.blocks@.len(),
        0 <= pos <= s.len(),
        path.len() == p.width_spec(),
        out.len() == p.width_spec(),
    ensures
        op.steps(s, b, pos, path, found, out) == {
            let q = spec::run_end(p, p.blocks@[b], s, pos);
            let (f, o) = skipped(op, b, pos, q, path, found, out);
            op.steps(s, b, q, path, f, o)
        },
    decreases s.len() - pos,
{
    let blk = p.blocks@[b];
    assert(block_ok(op, blk, b));
    if pos < s.len() && blk.run@.contains(spec::class_at(p, s, pos)) {
        let c = spec::class_at(p, s, pos);
        let t = op.trans@[b * op.stride + c as int];
        assert(op.classes[s[pos] as int] == c);
        assert(trans_edge(t) == (Edge::Go { looks: 0, saves: 0, wins: false, to: b as u32 }));
        assert(t.state != DEAD && t.state == b as u32 && t.looks == 0 && t.slots == 0 && !t.match_wins);
        if op.records(b) {
            lemma_run_looks(op, b);
            lemma_no_looks(s, pos, op.newline);
        }
        assert(op.records(b) ==> looks_spec(op.accept@[b]->Some_0.looks, s, pos, op.newline));
        assert(t.state as int == b);
        let found1 = if op.records(b) { Some(pos as usize) } else { found };
        let out1 = if op.records(b) {
            record_spec(path, op.slots as int, op.accept@[b]->Some_0.slots, pos as usize, out)
        } else {
            out
        };
        assert(op.steps(s, b, pos, path, found, out) == op.steps(s, b, pos + 1, path, found1, out1));
        lemma_skip(op, p, s, b, pos + 1, path, found1, out1);
        spec::lemma_run_end(p, blk, s, pos + 1);
        let q = spec::run_end(p, blk, s, pos);
        assert(q == spec::run_end(p, blk, s, pos + 1));
        if op.records(b) && q > pos + 1 {
            lemma_record_twice(path, op.slots as int, op.accept@[b]->Some_0.slots, pos as usize, (q - 1) as usize, out);
        }
    }
}

/// `fuel` turns of the lowered program from `st` answer as the table's
/// search from the same state, position, path and match.
proof fn lemma_sim(op: OnePass, p: Program, s: Seq<u8>, st: spec::IrState, fuel: nat)
    requires
        op.wf(),
        p.wf(),
        lowers(op, p),
        0 <= st.b < p.blocks@.len(),
        0 <= st.pos <= s.len(),
        fuel >= s.len() - st.pos + 1,
        st.path.len() == p.width_spec(),
        st.out.len() == p.width_spec(),
    ensures
        spec::ir_run(p, s, st, fuel) == Some(op.steps(s, st.b, st.pos, st.path, st.found, st.out)),
    decreases fuel,
{
    let len = s.len() as int;
    let blk = p.blocks@[st.b];
    assert(block_ok(op, blk, st.b));
    assert(super::block_wf(blk, p.blocks@.len() as int));
    if st.b == DEAD as int {
        assert(spec::run_end(p, blk, s, st.pos) == st.pos);
        if st.pos < len {
            assert(spec::edge_spec(blk, spec::class_at(p, s, st.pos)) == Edge::Stop);
        }
        lemma_dead(op, s, st.pos, st.path, st.found, st.out);
        return;
    }
    let pos = st.pos;
    let q = spec::run_end(p, blk, s, pos);
    spec::lemma_run_end(p, blk, s, pos);
    lemma_skip(op, p, s, st.b, pos, st.path, st.found, st.out);
    let (f, o) = skipped(op, st.b, pos, q, st.path, st.found, st.out);
    // A run that took a unit is a run: its state's record has no looks.
    if q > pos {
        assert(blk.run@.contains(spec::class_at(p, s, pos)));
        assert(blk.run@.len() > 0);
        if op.records(st.b) {
            lemma_run_looks(op, st.b);
            lemma_no_looks(s, q, op.newline);
            lemma_record_twice(
                st.path,
                op.slots as int,
                op.accept@[st.b]->Some_0.slots,
                (q - 1) as usize,
                q as usize,
                st.out,
            );
        }
    }
    if q >= len {
        assert(q == len);
        return;
    }
    let c = spec::class_at(p, s, q);
    assert((c as int) < op.stride);
    let t = op.trans@[st.b * op.stride + c as int];
    assert(spec::edge_spec(blk, c) == trans_edge(t));
    let (found1, out1, recorded) = spec::take_record(p, s, st, blk.record, q);
    assert(found1 == (if recorded { Some(q as usize) } else { st.found }));
    match trans_edge(t) {
        Edge::Stop => {
            assert(t.state == DEAD);
            let path1 = if t.slots != 0 { save_spec(st.path, t.slots, q as usize) } else { st.path };
            lemma_dead(op, s, q + 1, path1, found1, out1);
        },
        Edge::Go { looks, saves, wins, to } => {
            assert(t.state != DEAD && to == t.state && looks == t.looks && saves == t.slots && wins == t.match_wins);
            if !(wins && recorded) && !(looks != 0 && !looks_spec(looks, s, q, p.newline)) {
                let next = spec::IrState {
                    b: to as int,
                    pos: q + 1,
                    path: save_spec(st.path, saves, q as usize),
                    found: found1,
                    out: out1,
                };
                assert(spec::ir_turn(p, s, st) == Ok::<spec::IrState, (Option<usize>, Seq<usize>)>(next));
                if saves == 0 {
                    lemma_no_saves(st.path, q as usize);
                }
                assert(onepass::trans_wf(t, op.accept@.len() as int, op.stride as int)) by {
                    super::lemma_cell(st.b, c as int, op.stride as int, op.accept@.len() as int);
                }
                lemma_sim(op, p, s, next, (fuel - 1) as nat);
            }
        },
    }
}

/// The lowered program's search is the table's (JS4).
pub(crate) proof fn lemma_lowered_search(op: OnePass, p: Program, s: Seq<u8>, at: int, out: Seq<usize>)
    requires
        op.wf(),
        p.wf(),
        lowers(op, p),
        0 <= at <= s.len(),
        out.len() == p.width_spec(),
    ensures
        spec::ir_search(p, s, at, out) == Some(op.steps(s, op.start.state as int, at, unset_slots(p.width_spec() as nat), None, out)),
{
    let st = spec::ir_start(p, at, out);
    assert(st.path =~= unset_slots(p.width_spec() as nat));
    lemma_sim(op, p, s, st, (s.len() - at + 1) as nat);
}

// ---- The dense DFA's lowering (JS4 for `lower_dense`) ----

/// What a lowered dense table's program answers for the table's walk
/// result `mat` (its last match's end and whether it took the final
/// newline for a tail `$`), with the output slots `out` on entry: the end,
/// and slot 0 set to it exactly when the match took the newline.
pub(crate) open spec fn dense_answer(p: Program, mat: Option<(int, bool)>, out: Seq<usize>) -> (Option<usize>, Seq<usize>) {
    match mat {
        None => (None, out),
        Some((e, tail)) => (
            Some(e as usize),
            record_spec(
                unset_slots(p.width_spec() as nat),
                p.slots as int,
                if tail {
                    1u32
                } else {
                    0u32
                },
                e as usize,
                out,
            ),
        ),
    }
}

/// The walk reads an entry only through its row.
proof fn lemma_fwd_row(t: dense::Table, s: Seq<u8>, at: int, e1: u32, e2: u32, mat: Option<(int, bool)>)
    requires
        dense::row_of(e1) == dense::row_of(e2),
    ensures
        t.fwd(s, at, e1, mat) == t.fwd(s, at, e2, mat),
    decreases s.len() - at,
{
}

/// The walk over a block's run, from `pos`, is the walk from where the run
/// ends, with the same match: a run's classes come back to the state, and
/// a state with a run records nothing.
proof fn lemma_dense_skip(t: dense::Table, k: int, p: Program, s: Seq<u8>, b: int, pos: int, e: u32, mat: Option<(int, bool)>)
    requires
        t.wf(),
        lowers_dense(t, k, p),
        1 <= b < p.blocks@.len(),
        0 <= pos <= s.len(),
        dense::row_of(e) == b * t.stride,
    ensures
        t.fwd(s, pos, e, mat) == t.fwd(s, spec::run_end(p, p.blocks@[b], s, pos), e, mat),
    decreases s.len() - pos,
{
    let blk = p.blocks@[b];
    assert(dense_block_ok(t, blk, b, p.blocks@.len() as int));
    if pos < s.len() && blk.run@.contains(spec::class_at(p, s, pos)) {
        let c = spec::class_at(p, s, pos);
        let stride = t.stride as int;
        assert(t.classes[s[pos] as int] == c);
        let n = t.trans@[b * stride + c as int];
        assert(t.next(e, c as int) == n);
        assert(spec::edge_spec(blk, c) == dense_edge_spec(n, stride));
        assert(dense_edge_spec(n, stride) == (Edge::Go { looks: 0, saves: 0, wins: false, to: b as u32 }));
        assert(n & dense::F_DEAD == 0);
        assert(unit_entry_ok(n, stride, p.blocks@.len() as int));
        assert(dense::row_of(n) / stride == b);
        lemma_row(dense::row_of(n), stride, b);
        assert(blk.record is None);
        assert(n & dense::F_MATCH == 0);
        lemma_fwd_row(t, s, pos + 1, n, e, mat);
        lemma_dense_skip(t, k, p, s, b, pos + 1, e, mat);
    }
}

/// `fuel` turns of the lowered program from `st`, in the block of the
/// walk's entry `e`, answer as the walk from `e` with the match `mat`.
proof fn lemma_dense_sim(
    t: dense::Table,
    k: int,
    p: Program,
    s: Seq<u8>,
    st: spec::IrState,
    e: u32,
    mat: Option<(int, bool)>,
    out0: Seq<usize>,
    fuel: nat,
)
    requires
        t.wf(),
        p.wf(),
        lowers_dense(t, k, p),
        0 <= st.b < p.blocks@.len(),
        0 <= st.pos <= s.len(),
        fuel >= s.len() - st.pos + 1,
        dense::row_of(e) == st.b * t.stride,
        st.path == unset_slots(p.width_spec() as nat),
        out0.len() == p.width_spec(),
        (st.found, st.out) == dense_answer(p, mat, out0),
        mat matches Some((m, _)) ==> 0 <= m <= s.len(),
    ensures
        spec::ir_run(p, s, st, fuel) == Some(dense_answer(p, t.fwd(s, st.pos, e, mat), out0)),
    decreases fuel,
{
    let len = s.len() as int;
    let stride = t.stride as int;
    let ncl = stride - 2;
    let blk = p.blocks@[st.b];
    assert(dense_block_ok(t, blk, st.b, p.blocks@.len() as int));
    assert(super::block_wf(blk, p.blocks@.len() as int));
    lemma_no_looks(s, st.pos, p.newline);
    if st.b == 0 {
        assert(spec::run_end(p, blk, s, st.pos) == st.pos);
        if st.pos < len {
            let c = spec::class_at(p, s, st.pos);
            assert(t.classes[s[st.pos] as int] == c);
            assert(t.next(e, c as int) == t.trans@[c as int]);
            assert(t.trans@[c as int] & dense::F_DEAD != 0);
            assert(spec::edge_spec(blk, c) == Edge::Stop);
        } else {
            assert(t.next(e, ncl) == t.trans@[ncl]);
        }
        return;
    }
    let pos = st.pos;
    let q = spec::run_end(p, blk, s, pos);
    spec::lemma_run_end(p, blk, s, pos);
    lemma_dense_skip(t, k, p, s, st.b, pos, e, mat);
    lemma_no_looks(s, q, p.newline);
    let base = st.b * stride;
    if q >= len {
        assert(q == len);
        let n = t.next(e, ncl);
        assert(n == t.trans@[base + ncl]);
        assert(blk.end == dense_end(n));
        if n & dense::F_MATCH != 0 {
            let mask: u32 = if n & dense::F_TAIL != 0 { 1 } else { 0 };
            assert(blk.end == Some(Record { looks: 0, saves: mask }));
            match mat {
                Some((m, tl)) => {
                    lemma_record_twice(unset_slots(p.width_spec() as nat), p.slots as int, if tl { 1u32 } else { 0u32 }, m as usize, len as usize, out0);
                    lemma_record_mask(unset_slots(p.width_spec() as nat), p.slots as int, if tl { 1u32 } else { 0u32 }, mask, m as usize, len as usize, out0);
                },
                None => {},
            }
        }
        return;
    }
    let c = spec::class_at(p, s, q);
    assert(t.classes[s[q] as int] == c);
    assert((c as int) < ncl);
    let n = t.next(e, c as int);
    assert(n == t.trans@[base + c as int]);
    assert(spec::edge_spec(blk, c) == dense_edge_spec(n, stride));
    assert(unit_entry_ok(n, stride, p.blocks@.len() as int));
    let mat1 = if n & dense::F_MATCH != 0 { Some((q, n & dense::F_TAIL != 0)) } else { mat };
    if blk.record is Some {
        assert(n & dense::F_MATCH != 0);
        match mat {
            Some((m, tl)) => {
                lemma_record_twice(unset_slots(p.width_spec() as nat), p.slots as int, if tl { 1u32 } else { 0u32 }, m as usize, q as usize, out0);
                lemma_record_mask(unset_slots(p.width_spec() as nat), p.slots as int, if tl { 1u32 } else { 0u32 }, 0u32, m as usize, q as usize, out0);
            },
            None => {},
        }
    } else {
        assert(n & dense::F_MATCH == 0);
    }
    let (found1, out1, recorded) = spec::take_record(p, s, st, blk.record, q);
    assert((found1, out1) == dense_answer(p, mat1, out0));
    if n & dense::F_DEAD == 0 {
        let to = (dense::row_of(n) / stride) as u32;
        assert(to as int == dense::row_of(n) / stride);
        lemma_row(dense::row_of(n), stride, to as int);
        lemma_no_saves(st.path, q as usize);
        let next = spec::IrState { b: to as int, pos: q + 1, path: save_spec(st.path, 0, q as usize), found: found1, out: out1 };
        assert(spec::ir_turn(p, s, st) == Ok::<spec::IrState, (Option<usize>, Seq<usize>)>(next));
        lemma_dense_sim(t, k, p, s, next, n, mat1, out0, (fuel - 1) as nat);
    }
}

/// A row index that is a multiple of `stride` is its quotient's row.
proof fn lemma_row(row: int, stride: int, q: int)
    requires
        stride > 0,
        row % stride == 0,
        q == row / stride,
    ensures
        row == q * stride,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(row, stride);
    assert(q * stride == stride * q) by (nonlinear_arith);
}

/// Records with two masks over the same slots keep only the second's.
proof fn lemma_record_mask(path: Seq<usize>, n: int, m1: u32, m2: u32, a1: usize, a2: usize, out: Seq<usize>)
    requires
        out.len() <= 32,
    ensures
        record_spec(path, n, m2, a2, record_spec(path, n, m1, a1, out)) == record_spec(path, n, m2, a2, out),
{
    assert(record_spec(path, n, m2, a2, record_spec(path, n, m1, a1, out)) =~= record_spec(path, n, m2, a2, out));
}

/// The lowered dense table's program answers as the table's walk (JS4).
pub(crate) proof fn lemma_dense_search(t: dense::Table, k: int, p: Program, s: Seq<u8>, at: int, out: Seq<usize>)
    requires
        t.wf(),
        p.wf(),
        lowers_dense(t, k, p),
        0 <= at <= s.len(),
        out.len() == p.width_spec(),
    ensures
        spec::ir_search(p, s, at, out) == Some(dense_answer(p, t.fwd(s, at, t.starts[k], None), out)),
{
    let st = spec::ir_start(p, at, out);
    assert(st.path =~= unset_slots(p.width_spec() as nat));
    lemma_dense_sim(t, k, p, s, st, t.starts[k], None, out, (s.len() - at + 1) as nat);
}

} // verus!
