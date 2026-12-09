//! A repeated `\X` in the VM spec (verus/theorems/GB1.md, items 6 to 9;
//! #1356).
//!
//! A greedy, lazy or bounded `\X` repeat is one `RepeatOne` over
//! `Inst::ExtGrapheme` (#1354). Its item reads the window from its floor:
//! the Regional_Indicator count reads back to it (`cluster::ri_before`).
//! `spec::rep_local`, `rep_start`, `rep_back`, `take_run` and
//! `give_back_spec` take no window floor, and the backtracking JIT's proofs
//! (linear/native, vm/bt.rs) read them as they are, so the `\X` repeat is
//! specified here, beside them, with the floor:
//!
//! - [`xg_rep`]: the `RepeatOne` at `pc` repeats `\X`; [`rep_covered`] is
//!   it or `rep_local`.
//! - [`take_xg`]: the run of clusters from a position, each to where the
//!   forward walk ends it (`cluster::cluster_end`).
//! - [`give_back_x`]: the give-back, `cluster::xback` for `\X` (the
//!   backward walk `unicode::cluster_back` takes, GB1 item 15), which is
//!   `cluster::prev_bnd`, the boundary before the run's end, where
//!   [`xg_back_ok`] holds ([`lemma_xback_bnd_ok`], GB1 item 4), and
//!   `give_back_spec` for every other item.
//! - [`xrep_start`] and [`xrep_back`]: `rep_start` and `rep_back` with the
//!   window floor, the same for every repeat but a `\X` one.
//!
//! [`xg_back_ok`] is `cluster::cluster_run` with the window valid only up
//! to the run's end, not to the window's end: it is local, so LZ1's cut
//! windows answer the same ([`lemma_xrep_back_local`]), and in a window
//! valid from its floor it is `cluster_run` ([`lemma_xg_back_run`]).
//! The give-back is `prev_bnd` from it alone, whatever the window holds
//! past the run's end (#2293): both read the window below the end and the
//! character at it only, so the window cut at the end, which is valid
//! from its floor, gives back the same ([`lemma_xback_bnd_ok`]).
//! Every greedy choice point [`xrep_start`] pushes, and every one
//! [`xrep_back`] keeps, meets it in a window valid from its floor
//! ([`lemma_xrep_start_frame`], [`lemma_xrep_back_frame`]): the run's end
//! is a boundary of the clusters from its floor.

#[cfg(verus_keep_ghost)]
use super::cluster::{
    Walk, char_end, cluster_end, cluster_run, epx, gb_of, is_bnd, lemma_bnd_starts, lemma_prev_bnd,
    lemma_xback_bnd, next_ok, prev_bnd, ri_before, start_ok, valid_from, walk_last, walk_next,
    walk_start, xback, xback_loop,
};
#[cfg(verus_keep_ghost)]
use super::cluster::{lemma_joins_facts, lemma_last_cluster, lemma_walk_to};
#[cfg(verus_keep_ghost)]
use super::prog::{Inst, Program, RepeatMode};
#[cfg(verus_keep_ghost)]
use super::spec::{
    Choice, RepNext, char_at_spec, char_before_spec, give_back_spec, lazy_skips,
    lemma_char_at_local, lemma_char_before_local, lemma_rep_back_local, lemma_rep_local_is,
    lemma_rep_start_local, local_item, rep_back, rep_back_within, rep_choice, rep_local, rep_max,
    rep_start, rep_start_within, rep_want, ruled_out,
};
#[cfg(verus_keep_ghost)]
use super::spec::{back_char_spec, lemma_back_char_local, lemma_char_len};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::lemma_valid_char_at;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::{CodeUnit, cut_ok, first_bad, lemma_bad_cut};
#[cfg(verus_keep_ghost)]
use cg_pcre2_unicode::props::GraphemeBreak;
use vstd::prelude::*;

verus! {

// ---- The repeat ----

/// The `RepeatOne` at `pc` repeats `\X`: its item, at `pc + 1`, is
/// `ExtGrapheme`.
pub(crate) open spec fn xg_rep<U>(prog: Program<U>, pc: int) -> bool {
    &&& 0 <= pc
    &&& pc + 1 < prog.insts@.len()
    &&& pc + 2 <= usize::MAX
    &&& prog.insts@[pc] is RepeatOne
    &&& prog.insts@[pc + 1] is ExtGrapheme
}

/// The `RepeatOne`s the spec covers: a local item's ([`rep_local`]) or a
/// `\X`'s ([`xg_rep`]).
pub(crate) open spec fn rep_covered<U>(prog: Program<U>, pc: int) -> bool {
    rep_local(prog, pc) || xg_rep(prog, pc)
}

/// A `\X` repeat is not a local item's: [`rep_local`] stays false for it,
/// so every proof that reads `rep_local` is unchanged.
pub(crate) proof fn lemma_xg_rep_not_local<U>(prog: Program<U>, pc: int)
    requires
        xg_rep(prog, pc),
    ensures
        !rep_local(prog, pc),
        !local_item(prog.insts@[pc + 1]),
{
    lemma_rep_local_is(prog, pc);
}

/// The run of clusters from `pos` of the window `s` with floor `wf`, taken
/// while one starts and at most `want` of them: how many it took, and
/// where the last ends (`take_run`'s shape, with `cluster_end` as the
/// item's step).
#[verifier::opaque]
pub(crate) open spec fn take_xg<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, pos: int, want: nat) -> (nat, int)
    decreases want,
{
    if want == 0 {
        (0, pos)
    } else {
        match cluster_end(s, wf, utf, pos) {
            Some(e) => {
                let r = take_xg(s, wf, utf, e, (want - 1) as nat);
                ((r.0 + 1) as nat, r.1)
            },
            None => (0, pos),
        }
    }
}

/// What a `\X` run's give-back from `pos` to the floor `fl` is proved
/// for, as far as it reads: `cluster::cluster_run` with the window valid
/// from `wf` up to `pos` (not to its end), and `pos` not inside a
/// character.
pub(crate) open spec fn xg_back_ok<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, fl: int, pos: int) -> bool {
    &&& 0 <= wf <= fl < pos <= s.len()
    &&& (utf ==> first_bad(s.subrange(wf, pos)) == pos - wf)
    &&& next_ok(s, utf, fl)
    &&& next_ok(s, utf, pos)
    &&& is_bnd(s, wf, utf, fl, pos)
}

/// Where a greedy repeat's run of `item` ending at `pos` ends with one
/// item fewer, never below `floor`, in the window `s` with floor `wf`:
/// for `\X`, where `unicode::cluster_back` walks back to
/// (`cluster::xback`, GB1 item 15), in every window, which is the
/// boundary of the forward walk before `pos` (`cluster::prev_bnd`) where
/// the run is one ([`lemma_xg_back_bnd`]); for every other item,
/// `give_back_spec`.
pub(crate) open spec fn give_back_x<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    wf: int,
    item: Inst,
    pos: int,
    floor: int,
) -> Option<int> {
    if item is ExtGrapheme {
        if floor < pos {
            Some(xback(s, wf, prog.utf, floor, pos))
        } else {
            None
        }
    } else {
        give_back_spec(prog, s, item, pos, floor)
    }
}

/// `rep_start` with the window floor `wf`: a `\X` repeat takes the run of
/// clusters ([`take_xg`]), fails short of `min`, and else goes on at the
/// run's end with `rep_choice`'s choice point. No `\X` repeat fails at
/// once (`any_unit_spec` is false for it). Every other repeat is
/// `rep_start`'s.
pub(crate) open spec fn xrep_start<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    wf: int,
    pc: int,
    pos: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
) -> RepNext {
    if !xg_rep(prog, pc) {
        rep_start(prog, s, pc, pos, min, max, mode)
    } else {
        let r = take_xg(s, wf, prog.utf, pos, rep_want(min, max, mode));
        if r.0 < min {
            RepNext::Fail
        } else {
            RepNext::Go(r.1, rep_choice(pc, r.1, take_xg(s, wf, prog.utf, pos, min as nat).1, min, max, mode))
        }
    }
}

/// `rep_back` with the window floor `wf`: a greedy `\X` repeat gives back
/// one cluster ([`give_back_x`]), keeping the choice point while above its
/// floor `aux`; a lazy one takes one more cluster, failing on where none
/// starts, keeping the choice point while `aux - 1` counts are left. Every
/// other repeat is `rep_back`'s.
pub(crate) open spec fn xrep_back<U: CodeUnit>(prog: Program<U>, s: Seq<U>, wf: int, pc: int, pos: int, aux: int) -> RepNext {
    if !xg_rep(prog, pc) {
        rep_back(prog, s, pc, pos, aux)
    } else {
        match prog.insts@[pc] {
            Inst::RepeatOne { mode, .. } => match mode {
                RepeatMode::Greedy => if pos <= aux {
                    RepNext::Stuck
                } else {
                    match give_back_x(prog, s, wf, prog.insts@[pc + 1], pos, aux) {
                        Some(b) => RepNext::Go(
                            b,
                            if b > aux {
                                Some(Choice::Rep(pc, b, aux))
                            } else {
                                None
                            },
                        ),
                        None => RepNext::Stuck,
                    }
                },
                RepeatMode::Lazy => match cluster_end(s, wf, prog.utf, pos) {
                    None => RepNext::Fail,
                    Some(e) => if aux < 1 {
                        RepNext::Stuck
                    } else {
                        let more = if aux == usize::MAX {
                            aux
                        } else {
                            aux - 1
                        };
                        RepNext::Go(
                            e,
                            if more > 0 {
                                Some(Choice::Rep(pc, e, more))
                            } else {
                                None
                            },
                        )
                    },
                },
                RepeatMode::Possessive => RepNext::Stuck,
            },
            _ => RepNext::Stuck,
        }
    }
}

/// What a repeat's step at `pos` reads stays within `f`: `rep_start_within`
/// for every repeat but a `\X` one, whose run ends below `f`, or by `f`
/// when it took every count it wanted.
pub(crate) open spec fn xrep_start_within<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    wf: int,
    pc: int,
    pos: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
    f: int,
) -> bool {
    if xg_rep(prog, pc) {
        let r = take_xg(s, wf, prog.utf, pos, rep_want(min, max, mode));
        r.1 < f || (r.0 == rep_want(min, max, mode) && r.1 <= f)
    } else {
        rep_start_within(prog, s, pc, pos, min, max, mode, f)
    }
}

/// What backtracking onto `Rep(pc, pos, _)` reads stays within `f`:
/// `rep_back_within` for every repeat but a `\X` one, whose lazy next
/// cluster, if one starts, ends by `f`. (A greedy one reads only below
/// `pos` and the character at it.)
pub(crate) open spec fn xrep_back_within<U: CodeUnit>(prog: Program<U>, s: Seq<U>, wf: int, pc: int, pos: int, f: int) -> bool {
    if xg_rep(prog, pc) {
        (prog.insts@[pc] matches Inst::RepeatOne { mode, .. } && mode == RepeatMode::Lazy) ==> (cluster_end(
            s,
            wf,
            prog.utf,
            pos,
        ) matches Some(e) ==> e <= f)
    } else {
        rep_back_within(prog, s, pc, pos, f)
    }
}

// ---- The run of clusters ----

/// The walk's last state ends at or past where `w` does, within `s`.
pub(crate) proof fn lemma_walk_last_ge<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, w: Walk)
    requires
        w.end <= s.len(),
    ensures
        w.end <= walk_last(s, wf, utf, w).end <= s.len(),
    decreases s.len() - w.end,
{
    if let Some(n) = walk_next(s, wf, utf, w) {
        if w.end < n.end <= s.len() {
            lemma_walk_last_ge(s, wf, utf, n);
        }
    }
}

/// A cluster ends past where it starts and within the window.
pub(crate) proof fn lemma_cluster_end_within<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, x: int)
    ensures
        cluster_end(s, wf, utf, x) matches Some(e) ==> x < e <= s.len(),
{
    if let Some(w) = walk_start(s, utf, x) {
        lemma_walk_last_ge(s, wf, utf, w);
    }
}

/// A run's count is at most what it wanted; it ends at or past where it
/// started, past it and within the window when it took any.
pub(crate) proof fn lemma_take_xg_bounds<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, pos: int, want: nat)
    ensures
        take_xg(s, wf, utf, pos, want).0 <= want,
        pos <= take_xg(s, wf, utf, pos, want).1,
        take_xg(s, wf, utf, pos, want).0 == 0 ==> take_xg(s, wf, utf, pos, want).1 == pos,
        take_xg(s, wf, utf, pos, want).0 > 0 ==> pos < take_xg(s, wf, utf, pos, want).1 <= s.len(),
    decreases want,
{
    reveal_with_fuel(take_xg, 2);
    if want > 0 {
        lemma_cluster_end_within(s, wf, utf, pos);
        if let Some(e) = cluster_end(s, wf, utf, pos) {
            lemma_take_xg_bounds(s, wf, utf, e, (want - 1) as nat);
        }
    }
}

/// A run spans at least a unit a cluster: what the witness bridge needs
/// of a `\X` repeat's run outside UTF mode (`witness::run_move`).
pub(crate) proof fn lemma_take_xg_len<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, pos: int, want: nat)
    ensures
        take_xg(s, wf, utf, pos, want).1 - pos >= take_xg(s, wf, utf, pos, want).0,
    decreases want,
{
    reveal_with_fuel(take_xg, 2);
    if want > 0 {
        lemma_cluster_end_within(s, wf, utf, pos);
        if let Some(e) = cluster_end(s, wf, utf, pos) {
            lemma_take_xg_len(s, wf, utf, e, (want - 1) as nat);
        }
    }
}

/// A shorter run is a prefix of a longer one: wanting `m <= want` takes
/// `m` clusters ending by the longer run's end when the longer one took
/// that many, and is the longer run when it took fewer.
pub(crate) proof fn lemma_take_xg_prefix<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, pos: int, m: nat, want: nat)
    requires
        m <= want,
    ensures
        take_xg(s, wf, utf, pos, want).0 >= m ==> take_xg(s, wf, utf, pos, m).0 == m && take_xg(s, wf, utf, pos, m).1
            <= take_xg(s, wf, utf, pos, want).1,
        take_xg(s, wf, utf, pos, want).0 < m ==> take_xg(s, wf, utf, pos, m) == take_xg(s, wf, utf, pos, want),
    decreases m,
{
    reveal_with_fuel(take_xg, 2);
    if m > 0 {
        if let Some(e) = cluster_end(s, wf, utf, pos) {
            lemma_take_xg_prefix(s, wf, utf, e, (m - 1) as nat, (want - 1) as nat);
        }
    } else {
        lemma_take_xg_bounds(s, wf, utf, pos, want);
    }
}

/// A run that took `m` or more is the run to `m` followed by the run from
/// where that ends.
pub(crate) proof fn lemma_take_xg_split<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, pos: int, m: nat, want: nat)
    requires
        m <= want,
        take_xg(s, wf, utf, pos, want).0 >= m,
    ensures
        take_xg(s, wf, utf, take_xg(s, wf, utf, pos, m).1, (want - m) as nat) == (
            (take_xg(s, wf, utf, pos, want).0 - m) as nat,
            take_xg(s, wf, utf, pos, want).1,
        ),
    decreases m,
{
    reveal_with_fuel(take_xg, 2);
    if m > 0 {
        let e = cluster_end(s, wf, utf, pos)->0;
        lemma_take_xg_split(s, wf, utf, e, (m - 1) as nat, (want - 1) as nat);
    }
}

/// A run's end is a boundary of the clusters from where it started.
pub(crate) proof fn lemma_take_xg_bnd<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, pos: int, want: nat)
    ensures
        is_bnd(s, wf, utf, pos, take_xg(s, wf, utf, pos, want).1),
    decreases want,
{
    reveal_with_fuel(take_xg, 2);
    if want > 0 {
        lemma_cluster_end_within(s, wf, utf, pos);
        if let Some(e) = cluster_end(s, wf, utf, pos) {
            lemma_take_xg_bnd(s, wf, utf, e, (want - 1) as nat);
            lemma_take_xg_bounds(s, wf, utf, e, (want - 1) as nat);
            let x = take_xg(s, wf, utf, pos, want).1;
            assert(is_bnd(s, wf, utf, e, x));
            reveal_with_fuel(is_bnd, 2);
        }
    }
}

/// Where `Machine::item_run`'s loop stands in a `\X` run from `pos0`
/// (`spec::run_so_far`, with [`take_xg`]): `count` clusters taken, ending
/// at `end`, are the start of the run that wants `want` (and of the one
/// that wants `min`, until it has them), and `floor` is where the minimum
/// ended once it was reached (`pos0` before).
#[verifier::opaque]
pub(crate) open spec fn xg_so_far<U: CodeUnit>(
    s: Seq<U>,
    wf: int,
    utf: bool,
    pos0: int,
    want: nat,
    min: nat,
    count: nat,
    end: int,
    floor: int,
) -> bool {
    let w = take_xg(s, wf, utf, end, (want - count) as nat);
    let m = take_xg(s, wf, utf, end, (min - count) as nat);
    &&& count <= want
    &&& take_xg(s, wf, utf, pos0, want) == ((count + w.0) as nat, w.1)
    &&& (count <= min ==> take_xg(s, wf, utf, pos0, min) == ((count + m.0) as nat, m.1))
    &&& (count >= min ==> floor == take_xg(s, wf, utf, pos0, min).1)
    &&& (count < min ==> floor == pos0)
}

/// [`xg_so_far`] before the loop takes any.
pub(crate) proof fn lemma_xg_begin<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, pos0: int, want: nat, min: nat)
    ensures
        xg_so_far(s, wf, utf, pos0, want, min, 0, pos0, pos0),
{
    reveal_with_fuel(take_xg, 2);
    reveal(xg_so_far);
}

/// [`xg_so_far`] after one more cluster, which ends at `e`.
pub(crate) proof fn lemma_xg_next<U: CodeUnit>(
    s: Seq<U>,
    wf: int,
    utf: bool,
    pos0: int,
    want: nat,
    min: nat,
    count: nat,
    end: int,
    floor: int,
    e: int,
)
    requires
        xg_so_far(s, wf, utf, pos0, want, min, count, end, floor),
        count < want,
        cluster_end(s, wf, utf, end) == Some(e),
    ensures
        xg_so_far(s, wf, utf, pos0, want, min, count + 1, e, if count + 1 == min {
            e
        } else {
            floor
        }),
{
    reveal_with_fuel(take_xg, 2);
    reveal(xg_so_far);
    if count + 1 <= min {
        assert(take_xg(s, wf, utf, e, 0) == (0nat, e));
    }
}

/// [`xg_so_far`] at the run's end, where the loop took all it wanted or no
/// cluster starts: the run is what the loop took.
pub(crate) proof fn lemma_xg_end<U: CodeUnit>(
    s: Seq<U>,
    wf: int,
    utf: bool,
    pos0: int,
    want: nat,
    min: nat,
    count: nat,
    end: int,
    floor: int,
)
    requires
        xg_so_far(s, wf, utf, pos0, want, min, count, end, floor),
        count == want || cluster_end(s, wf, utf, end) is None,
    ensures
        take_xg(s, wf, utf, pos0, want) == (count, end),
        count >= min ==> floor == take_xg(s, wf, utf, pos0, min).1,
{
    reveal_with_fuel(take_xg, 2);
    reveal(xg_so_far);
}

// ---- Locality (LZ1's cut windows) ----

/// [`ri_before`] is local: below the cut `f`, the window cut there counts
/// the same Regional_Indicators back to the floor.
pub(crate) proof fn lemma_ri_before_local<U: CodeUnit>(w: Seq<U>, wf: int, f: int, utf: bool, p: int)
    requires
        0 <= wf,
        p < f <= w.len(),
    ensures
        ri_before(w.subrange(0, f), wf, utf, p) == ri_before(w, wf, utf, p),
    decreases p - wf,
{
    reveal(char_before_spec);
    if wf < p {
        lemma_char_before_local(w, wf, f, utf, p);
        if let Some((c, n)) = char_before_spec(w, wf, utf, p) {
            if 1 <= n <= p - wf {
                lemma_ri_before_local(w, wf, f, utf, p - n);
            }
        }
    }
}

/// The walk is local: in a valid stretch `[wf, f)`, from a state that ends
/// by `f`, a walk that stops by `f` stops at the same state in the window
/// cut at `f`.
pub(crate) proof fn lemma_walk_last_local<U: CodeUnit>(w: Seq<U>, wf: int, f: int, utf: bool, z: Walk)
    requires
        0 <= wf <= z.left < z.end <= f <= w.len(),
        first_bad(w.subrange(wf, f)) == f - wf,
        walk_last(w, wf, utf, z).end <= f,
    ensures
        walk_last(w.subrange(0, f), wf, utf, z) == walk_last(w, wf, utf, z),
    decreases w.len() - z.end,
{
    let c = w.subrange(0, f);
    if z.end < f {
        lemma_char_at_local(w, wf, f, utf, z.end);
        lemma_ri_before_local(w, wf, f, utf, z.left);
        assert(walk_next(c, wf, utf, z) == walk_next(w, wf, utf, z));
        if let Some(v) = walk_next(w, wf, utf, z) {
            lemma_walk_last_local(w, wf, f, utf, v);
        }
    } else {
        reveal(char_at_spec);
        assert(walk_next(c, wf, utf, z) is None);
        if let Some(v) = walk_next(w, wf, utf, z) {
            if z.end < v.end <= w.len() {
                lemma_walk_last_ge(w, wf, utf, v);
            }
        }
    }
}

/// `cluster_end` is local: in a valid stretch `[wf, f)`, a cluster at `x`
/// inside it that ends by `f`, or none, is the same in the window cut at
/// `f`. (The walk reads the character at the cluster's end to see it
/// break; at `f` the cut has none, and the window breaks there too, as
/// its cluster ends there.)
pub(crate) proof fn lemma_cluster_end_local<U: CodeUnit>(w: Seq<U>, wf: int, f: int, utf: bool, x: int)
    requires
        0 <= wf <= x < f <= w.len(),
        first_bad(w.subrange(wf, f)) == f - wf,
        cluster_end(w, wf, utf, x) matches Some(e) ==> e <= f,
    ensures
        cluster_end(w.subrange(0, f), wf, utf, x) == cluster_end(w, wf, utf, x),
{
    lemma_char_at_local(w, wf, f, utf, x);
    assert(walk_start(w.subrange(0, f), utf, x) == walk_start(w, utf, x));
    if let Some(z) = walk_start(w, utf, x) {
        lemma_walk_last_local(w, wf, f, utf, z);
    }
}

/// A run of clusters is local: in a valid stretch `[wf, f)`, a run from
/// `pos` that ends below `f`, or by `f` when it took all it wanted, takes
/// the same clusters in the window cut at `f`.
pub(crate) proof fn lemma_take_xg_local<U: CodeUnit>(w: Seq<U>, wf: int, f: int, utf: bool, pos: int, want: nat)
    requires
        0 <= wf <= pos,
        wf <= f <= w.len(),
        first_bad(w.subrange(wf, f)) == f - wf,
        take_xg(w, wf, utf, pos, want).1 < f || (take_xg(w, wf, utf, pos, want).0 == want && take_xg(w, wf, utf, pos, want).1
            <= f),
    ensures
        take_xg(w.subrange(0, f), wf, utf, pos, want) == take_xg(w, wf, utf, pos, want),
    decreases want,
{
    reveal_with_fuel(take_xg, 2);
    if want > 0 {
        lemma_cluster_end_within(w, wf, utf, pos);
        if let Some(e) = cluster_end(w, wf, utf, pos) {
            lemma_take_xg_bounds(w, wf, utf, e, (want - 1) as nat);
            lemma_cluster_end_local(w, wf, f, utf, pos);
            lemma_take_xg_local(w, wf, f, utf, e, (want - 1) as nat);
        } else {
            lemma_cluster_end_local(w, wf, f, utf, pos);
        }
    }
}

/// [`is_bnd`] and [`prev_bnd`] are local: in a valid stretch `[wf, f)`,
/// from `from` inside it, a boundary `x` by `f` is one in the window cut
/// at `f`, and the boundary before it is the same.
pub(crate) proof fn lemma_bnd_local<U: CodeUnit>(w: Seq<U>, wf: int, f: int, utf: bool, from: int, x: int)
    requires
        0 <= wf <= from,
        x <= f <= w.len(),
        first_bad(w.subrange(wf, f)) == f - wf,
        is_bnd(w, wf, utf, from, x),
    ensures
        is_bnd(w.subrange(0, f), wf, utf, from, x),
        prev_bnd(w.subrange(0, f), wf, utf, from, x) == prev_bnd(w, wf, utf, from, x),
    decreases x - from,
{
    if x > from {
        let e = cluster_end(w, wf, utf, from)->0;
        assert(from < e <= x);
        lemma_cluster_end_local(w, wf, f, utf, from);
        lemma_bnd_local(w, wf, f, utf, e, x);
    }
}

/// [`xg_back_ok`] is local: in a valid stretch `[wf, f)`, at `pos` below
/// `f`, the window cut at `f` meets it exactly when the window does, and
/// gives back to the same boundary.
pub(crate) proof fn lemma_xg_back_ok_local<U: CodeUnit>(w: Seq<U>, wf: int, f: int, utf: bool, fl: int, pos: int)
    requires
        0 <= wf <= fl < pos < f <= w.len(),
        first_bad(w.subrange(wf, f)) == f - wf,
    ensures
        xg_back_ok(w.subrange(0, f), wf, utf, fl, pos) == xg_back_ok(w, wf, utf, fl, pos),
        xg_back_ok(w, wf, utf, fl, pos) ==> prev_bnd(w.subrange(0, f), wf, utf, fl, pos) == prev_bnd(w, wf, utf, fl, pos),
{
    let c = w.subrange(0, f);
    assert(c.subrange(wf, pos) =~= w.subrange(wf, pos));
    assert(c[fl] == w[fl]);
    assert(c[pos] == w[pos]);
    if is_bnd(w, wf, utf, fl, pos) {
        lemma_bnd_local(w, wf, f, utf, fl, pos);
    }
    if is_bnd(c, wf, utf, fl, pos) {
        // The converse: the cut's boundaries are the window's.
        lemma_bnd_unlocal(w, wf, f, utf, fl, pos);
    }
}

/// `cluster::epx` is local: below the cut `f`, the window cut there reads
/// the same characters back.
proof fn lemma_epx_local<U: CodeUnit>(w: Seq<U>, wf: int, f: int, utf: bool, y: int, fl: int)
    requires
        0 <= wf,
        y < f <= w.len(),
    ensures
        epx(w.subrange(0, f), wf, utf, y, fl) == epx(w, wf, utf, y, fl),
    decreases y - fl,
{
    if y > fl {
        if wf < y {
            lemma_char_before_local(w, wf, f, utf, y);
        } else {
            reveal(char_before_spec);
        }
        if let Some((c, n)) = char_before_spec(w, wf, utf, y) {
            if 1 <= n <= y - fl {
                lemma_epx_local(w, wf, f, utf, y - n, fl);
            }
        }
    }
}

/// `cluster::char_end` is local at `x` below the cut `f`.
proof fn lemma_char_end_local<U: CodeUnit>(w: Seq<U>, wf: int, f: int, utf: bool, x: int)
    requires
        0 <= wf,
        x < f <= w.len(),
    ensures
        char_end(w.subrange(0, f), wf, utf, x) == char_end(w, wf, utf, x),
{
    if wf < x {
        lemma_char_before_local(w, wf, f, utf, x);
    } else {
        reveal(char_before_spec);
    }
}

/// `cluster::xback_loop` is local: from `x` below the cut `f`, the window
/// cut there walks back the same way.
proof fn lemma_xback_loop_local<U: CodeUnit>(
    w: Seq<U>,
    wf: int,
    f: int,
    utf: bool,
    fl: int,
    x: int,
    cgb: GraphemeBreak,
    ri_even: Option<bool>,
)
    requires
        0 <= wf,
        x < f <= w.len(),
    ensures
        xback_loop(w.subrange(0, f), wf, utf, fl, x, cgb, ri_even) == xback_loop(w, wf, utf, fl, x, cgb, ri_even),
    decreases x - fl,
{
    if x > fl {
        lemma_char_end_local(w, wf, f, utf, x);
        lemma_ri_before_local(w, wf, f, utf, x);
        if let Some((pv, plen)) = char_end(w, wf, utf, x) {
            if 1 <= plen {
                lemma_epx_local(w, wf, f, utf, x - plen, fl);
            }
            if 1 <= plen < x - fl {
                let pgb = gb_of(pv);
                let rr = pgb == GraphemeBreak::RegionalIndicator && cgb == GraphemeBreak::RegionalIndicator;
                let even = match ri_even {
                    Some(e) => e,
                    None => ri_before(w, wf, utf, x) % 2 == 0,
                };
                lemma_xback_loop_local(w, wf, f, utf, fl, x - plen, pgb, if rr { Some(!even) } else { None });
            }
        }
    }
}

/// `cluster::xback` is local (GB1 item 15): in a valid stretch `[wf, f)`,
/// from `pos` below `f`, the window cut at `f` gives back to the same
/// place. It reads back from `pos` and the character that starts there.
proof fn lemma_xback_local<U: CodeUnit>(w: Seq<U>, wf: int, f: int, utf: bool, fl: int, pos: int)
    requires
        0 <= wf <= pos < f <= w.len(),
        first_bad(w.subrange(wf, f)) == f - wf,
    ensures
        xback(w.subrange(0, f), wf, utf, fl, pos) == xback(w, wf, utf, fl, pos),
{
    lemma_char_end_local(w, wf, f, utf, pos);
    lemma_char_at_local(w, wf, f, utf, pos);
    if pos >= 1 {
        lemma_back_char_local(w, f, pos - 1, fl);
    }
    if let Some((cv, clen)) = char_end(w, wf, utf, pos) {
        if !(clen >= pos - fl || clen < 1) {
            let cgb = gb_of(cv);
            lemma_xback_loop_local(
                w,
                wf,
                f,
                utf,
                fl,
                pos - clen,
                cgb,
                if cgb == GraphemeBreak::RegionalIndicator && (char_at_spec(w, utf, pos) matches Some((c, _)) && gb_of(c)
                    == GraphemeBreak::RegionalIndicator) {
                    Some(false)
                } else {
                    None
                },
            );
        }
    }
}

/// Where the run from `fl` to `pos` meets [`xg_back_ok`], whatever the
/// window holds past `pos`, a `\X` gives back to the boundary of the
/// forward walk before `pos` (GB1 items 4 and 15, #2293):
/// [`give_back_x`]'s backward walk is `cluster::prev_bnd` there
/// ([`lemma_xback_bnd_ok`]).
pub(crate) proof fn lemma_xg_back_bnd<U: CodeUnit>(prog: Program<U>, s: Seq<U>, wf: int, fl: int, pos: int)
    requires
        xg_back_ok(s, wf, prog.utf, fl, pos),
    ensures
        give_back_x(prog, s, wf, Inst::ExtGrapheme, pos, fl) == Some(prev_bnd(s, wf, prog.utf, fl, pos)),
{
    lemma_xback_bnd_ok(s, wf, prog.utf, fl, pos);
}

/// The walk's last state from `w` stops: no character is taken at its
/// end, in every window.
proof fn lemma_walk_last_stops<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, w: Walk)
    ensures
        walk_next(s, wf, utf, walk_last(s, wf, utf, w)) is None,
    decreases s.len() - w.end,
{
    if let Some(v) = walk_next(s, wf, utf, w) {
        lemma_walk_last_stops(s, wf, utf, v);
    }
}

/// In a valid stretch `[wf, f)`, the character at `y`, not inside a
/// character, that ends at `f` reads back from `f` with `char_before`
/// (`cluster::char_end`), whatever the window holds from `f` on. Unlike
/// `lemma_char_before_local`, the read sits at the cut: a well-formed
/// character ends there, so the unchecked read past it is never taken.
proof fn lemma_char_end_at_cut<U: CodeUnit>(w: Seq<U>, wf: int, f: int, utf: bool, y: int)
    requires
        0 <= wf <= y < f <= w.len(),
        utf ==> first_bad(w.subrange(wf, f)) == f - wf,
        next_ok(w, utf, y),
        char_at_spec(w, utf, y) matches Some((_, n)) && y + n == f,
    ensures
        char_end(w, wf, utf, f) == char_at_spec(w, utf, y),
{
    reveal(char_at_spec);
    reveal(char_before_spec);
    if utf && !w[y].spec_single() {
        lemma_valid_char_at(w, wf, f, y);
        U::lemma_char_shape(w, y);
        U::lemma_char_ends(w, y);
        let st = U::spec_step(w, y);
        assert(st == f);
        let len = w.len() as int;
        let t = w.subrange(wf, len);
        let j = y - wf;
        assert(t.subrange(j, j + (st - y)) =~= w.subrange(y, st));
        U::lemma_char_local(w, y, t, j);
        U::lemma_char_ends(t, j);
        assert(t[j] == w[y]);
    }
}

/// The last character of the cluster before a boundary `pos` of a run
/// ([`cluster_run`]) starts where no character is inside: at the
/// cluster's start, or where the walk's previous state ended.
proof fn lemma_last_left_ok<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, fl: int, pos: int)
    requires
        cluster_run(s, wf, utf, fl, pos),
    ensures
        next_ok(s, utf, walk_last(s, wf, utf, walk_start(s, utf, prev_bnd(s, wf, utf, fl, pos))->0).left),
{
    lemma_last_cluster(s, wf, utf, fl, pos);
    let b = prev_bnd(s, wf, utf, fl, pos);
    let w0 = walk_start(s, utf, b)->0;
    let zl = walk_last(s, wf, utf, w0);
    assert(start_ok(s, wf, utf, fl, fl));
    lemma_prev_bnd(s, wf, utf, fl, pos);
    lemma_bnd_starts(s, wf, utf, fl, fl, b);
    lemma_walk_to(s, wf, utf, fl, w0, pos);
    if zl != w0 {
        lemma_walk_to(s, wf, utf, fl, w0, zl.left);
    }
}

/// Where the run from `fl` to `pos` meets [`xg_back_ok`], the backward
/// walk `cluster::xback` returns the boundary before `pos`,
/// `cluster::prev_bnd` (GB1 items 4 and 15, #2293), whatever the window
/// holds past `pos`. Both read the window below `pos` and the character
/// at `pos` only: in the window cut at `pos`, valid from its floor, the
/// run is a `cluster_run` and `lemma_xback_bnd` gives it; the cut reads
/// the same last character back from `pos` ([`lemma_char_end_at_cut`])
/// and walks back the same way below it (`lemma_xback_loop_local`); and
/// where a Regional_Indicator starts at `pos` after one, the forward walk
/// broke there, so the Regional_Indicators ending at the last one's start
/// are odd, the parity `xback` assumes.
pub(crate) proof fn lemma_xback_bnd_ok<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, fl: int, pos: int)
    requires
        xg_back_ok(s, wf, utf, fl, pos),
    ensures
        xback(s, wf, utf, fl, pos) == prev_bnd(s, wf, utf, fl, pos),
{
    if !utf {
        lemma_xg_back_run(s, wf, utf, fl, pos);
        lemma_xback_bnd(s, wf, utf, fl, pos);
    } else {
        let c = s.subrange(0, pos);
        assert(c.subrange(wf, pos) =~= s.subrange(wf, pos));
        assert(c.subrange(wf, c.len() as int) =~= s.subrange(wf, pos));
        assert(c[fl] == s[fl]);
        lemma_bnd_local(s, wf, pos, utf, fl, pos);
        assert(cluster_run(c, wf, utf, fl, pos));
        lemma_xback_bnd(c, wf, utf, fl, pos);
        lemma_last_cluster(c, wf, utf, fl, pos);
        lemma_last_left_ok(c, wf, utf, fl, pos);
        let b = prev_bnd(c, wf, utf, fl, pos);
        let w0 = walk_start(c, utf, b)->0;
        let zl = walk_last(c, wf, utf, w0);
        let (p, n) = char_at_spec(c, utf, zl.left)->0;
        // The last character reads back from `pos` in the window as in the cut.
        lemma_char_at_local(s, wf, pos, utf, zl.left);
        assert(c[zl.left] == s[zl.left]);
        lemma_char_end_at_cut(s, wf, pos, utf, zl.left);
        assert(char_end(s, wf, utf, pos) == Some((p, n)));
        assert(char_end(c, wf, utf, pos) == Some((p, n)));
        reveal(char_at_spec);
        assert(char_at_spec(c, utf, pos) is None);
        if n < pos - fl {
            let x = pos - n;
            let cgb = gb_of(p);
            lemma_xback_loop_local(s, wf, pos, utf, fl, x, cgb, None);
            if cgb == GraphemeBreak::RegionalIndicator && (char_at_spec(s, utf, pos) matches Some((r, _)) && gb_of(r)
                == GraphemeBreak::RegionalIndicator) {
                // The window's walk of the last cluster is the cut's, and
                // stops at `pos` before a Regional_Indicator.
                lemma_char_at_local(s, wf, pos, utf, b);
                assert(walk_start(s, utf, b) == walk_start(c, utf, b));
                lemma_prev_bnd(s, wf, utf, fl, pos);
                assert(cluster_end(s, wf, utf, b) == Some(pos));
                lemma_walk_last_local(s, wf, pos, utf, w0);
                lemma_walk_last_stops(s, wf, utf, w0);
                lemma_char_len(s, utf, pos);
                lemma_joins_facts();
                assert(walk_next(s, wf, utf, zl) is None);
                // So the Regional_Indicators ending at `x` are odd: the
                // seed `Some(false)` is what the loop would count.
                assert(ri_before(s, wf, utf, x) % 2 != 0);
            }
        }
    }
}

/// The converse of [`lemma_bnd_local`]: a boundary of the window cut at
/// `f` is one of the window.
proof fn lemma_bnd_unlocal<U: CodeUnit>(w: Seq<U>, wf: int, f: int, utf: bool, from: int, x: int)
    requires
        0 <= wf <= from,
        f <= w.len(),
        x < f,
        first_bad(w.subrange(wf, f)) == f - wf,
        is_bnd(w.subrange(0, f), wf, utf, from, x),
    ensures
        is_bnd(w, wf, utf, from, x),
    decreases x - from,
{
    let c = w.subrange(0, f);
    if x > from {
        let e = cluster_end(c, wf, utf, from)->0;
        lemma_cluster_end_within(c, wf, utf, from);
        assert(from < e <= x);
        lemma_cluster_end_cut(w, wf, f, utf, from);
        lemma_bnd_unlocal(w, wf, f, utf, e, x);
    }
}

/// A cluster of the window cut at `f`, at `x` inside a valid stretch
/// `[wf, f)`, is the window's whenever the window's ends by `f`; and where
/// the window's ends past `f`, the cut's ends at `f`, which no character
/// past `f` changes: the window's then ends by `f` too when `f` ends the
/// stretch where no character starts.
proof fn lemma_cluster_end_cut<U: CodeUnit>(w: Seq<U>, wf: int, f: int, utf: bool, x: int)
    requires
        0 <= wf <= x < f <= w.len(),
        first_bad(w.subrange(wf, f)) == f - wf,
        cluster_end(w.subrange(0, f), wf, utf, x) matches Some(e) && e < f,
    ensures
        cluster_end(w, wf, utf, x) == cluster_end(w.subrange(0, f), wf, utf, x),
{
    let c = w.subrange(0, f);
    lemma_char_at_local(w, wf, f, utf, x);
    assert(walk_start(c, utf, x) == walk_start(w, utf, x));
    let z = walk_start(w, utf, x)->0;
    lemma_walk_last_cut(w, wf, f, utf, z);
}

/// The walk of the window cut at `f` that stops below `f` is the window's.
proof fn lemma_walk_last_cut<U: CodeUnit>(w: Seq<U>, wf: int, f: int, utf: bool, z: Walk)
    requires
        0 <= wf <= z.left < z.end <= f <= w.len(),
        first_bad(w.subrange(wf, f)) == f - wf,
        walk_last(w.subrange(0, f), wf, utf, z).end < f,
    ensures
        walk_last(w, wf, utf, z) == walk_last(w.subrange(0, f), wf, utf, z),
    decreases w.len() - z.end,
{
    let c = w.subrange(0, f);
    if z.end < f {
        lemma_char_at_local(w, wf, f, utf, z.end);
        lemma_ri_before_local(w, wf, f, utf, z.left);
        assert(walk_next(c, wf, utf, z) == walk_next(w, wf, utf, z));
        if let Some(v) = walk_next(c, wf, utf, z) {
            if z.end < v.end <= c.len() {
                lemma_walk_last_cut(w, wf, f, utf, v);
            }
        }
    }
}

// ---- The spec's repeat is the old one but for `\X` ----

/// [`xrep_start`] and [`xrep_back`] are `rep_start` and `rep_back` for
/// every repeat but a `\X` one, and so are their read bounds.
pub(crate) proof fn lemma_xrep_plain<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    wf: int,
    pc: int,
    pos: int,
    aux: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
    f: int,
)
    requires
        !xg_rep(prog, pc),
    ensures
        xrep_start(prog, s, wf, pc, pos, min, max, mode) == rep_start(prog, s, pc, pos, min, max, mode),
        xrep_back(prog, s, wf, pc, pos, aux) == rep_back(prog, s, pc, pos, aux),
        xrep_start_within(prog, s, wf, pc, pos, min, max, mode, f) == rep_start_within(prog, s, pc, pos, min, max, mode, f),
        xrep_back_within(prog, s, wf, pc, pos, f) == rep_back_within(prog, s, pc, pos, f),
{
}

/// The give-back is `give_back_spec` for every item but `\X`.
pub(crate) proof fn lemma_give_back_x_plain<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    wf: int,
    item: Inst,
    pos: int,
    floor: int,
)
    requires
        !(item is ExtGrapheme),
    ensures
        give_back_x(prog, s, wf, item, pos, floor) == give_back_spec(prog, s, item, pos, floor),
{
}

/// In a window valid from its floor, [`xg_back_ok`] is
/// `cluster::cluster_run`, what `unicode::cluster_back` is proved for.
pub(crate) proof fn lemma_xg_back_run<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, fl: int, pos: int)
    requires
        valid_from(s, wf, utf),
        xg_back_ok(s, wf, utf, fl, pos),
    ensures
        cluster_run(s, wf, utf, fl, pos),
{
}

// ---- Locality of the repeat's steps ----

/// A repeat's step is local (VS3's step lemma, `lemma_rep_start_local`,
/// with `\X`): in UTF mode, in a valid stretch `[wf, f)` that ends where
/// no character starts, a repeat at `pos` inside it whose reads stay
/// within `f` steps the same way in the window cut at `f`.
pub(crate) proof fn lemma_xrep_start_local<U: CodeUnit>(
    prog: Program<U>,
    w: Seq<U>,
    wf: int,
    f: int,
    pc: int,
    pos: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
)
    requires
        prog.utf,
        0 <= wf <= pos < f <= w.len(),
        first_bad(w.subrange(wf, f)) == f - wf,
        f == w.len() || !U::spec_char_at(w, f),
        xrep_start_within(prog, w, wf, pc, pos, min, max, mode, f),
    ensures
        xrep_start(prog, w.subrange(0, f), wf, pc, pos, min, max, mode) == xrep_start(prog, w, wf, pc, pos, min, max, mode),
{
    if !xg_rep(prog, pc) {
        lemma_rep_start_local(prog, w, wf, f, pc, pos, min, max, mode);
    } else {
        let utf = prog.utf;
        let want = rep_want(min, max, mode);
        lemma_take_xg_local(w, wf, f, utf, pos, want);
        lemma_take_xg_bounds(w, wf, utf, pos, want);
        if min as nat <= want {
            lemma_take_xg_prefix(w, wf, utf, pos, min as nat, want);
            lemma_take_xg_bounds(w, wf, utf, pos, min as nat);
            lemma_take_xg_local(w, wf, f, utf, pos, min as nat);
        }
    }
}

/// Backtracking onto a repeat's choice point is local (VS3's
/// `lemma_rep_back_local`, with `\X`): at a run's end `pos` inside a valid
/// stretch `[wf, f)` that ends where no character starts, where a lazy
/// repeat's next cluster ends by `f`, it answers the same in the window
/// cut at `f`. A greedy `\X` gives back by what [`xg_back_ok`] reads, at
/// and below `pos`.
pub(crate) proof fn lemma_xrep_back_local<U: CodeUnit>(
    prog: Program<U>,
    w: Seq<U>,
    wf: int,
    f: int,
    pc: int,
    pos: int,
    aux: int,
)
    requires
        prog.utf,
        0 <= wf <= pos < f <= w.len(),
        first_bad(w.subrange(wf, f)) == f - wf,
        f == w.len() || !U::spec_char_at(w, f),
        xrep_back_within(prog, w, wf, pc, pos, f),
    ensures
        xrep_back(prog, w.subrange(0, f), wf, pc, pos, aux) == xrep_back(prog, w, wf, pc, pos, aux),
{
    if !xg_rep(prog, pc) {
        lemma_rep_back_local(prog, w, wf, f, pc, pos, aux);
    } else {
        let utf = prog.utf;
        if let Inst::RepeatOne { mode, .. } = prog.insts@[pc] {
            if mode == RepeatMode::Lazy {
                lemma_cluster_end_local(w, wf, f, utf, pos);
            } else if mode == RepeatMode::Greedy && aux < pos {
                lemma_xback_local(w, wf, f, utf, aux, pos);
            }
        }
    }
}

// ---- The frames: a greedy run's end is a boundary from its floor ----

/// In a window valid from `wf`, a prefix of it that ends where no
/// character starts is valid.
proof fn lemma_valid_prefix<U: CodeUnit>(s: Seq<U>, wf: int, x: int)
    requires
        valid_from(s, wf, true),
        wf <= x <= s.len(),
        next_ok(s, true, x),
    ensures
        first_bad(s.subrange(wf, x)) == x - wf,
{
    let t = s.subrange(wf, s.len() as int);
    let k = x - wf;
    lemma_bad_cut(t, k, 0);
    if k < t.len() {
        assert(t[k] == s[x]);
    }
    assert(cut_ok(t, k));
    assert(t.subrange(0, k) =~= s.subrange(wf, x));
}

/// In a window valid from `wf`, every greedy choice point a `\X` repeat
/// pushes from a position `pos` not inside a character gives back:
/// its run's end is a boundary of the clusters from its floor
/// ([`xg_back_ok`], so `cluster::cluster_run`).
pub(crate) proof fn lemma_xrep_start_frame<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    wf: int,
    pc: int,
    pos: int,
    min: u32,
    max: u32,
    mode: RepeatMode,
)
    requires
        xg_rep(prog, pc),
        valid_from(s, wf, prog.utf),
        0 <= wf <= pos <= s.len(),
        next_ok(s, prog.utf, pos),
    ensures
        mode == RepeatMode::Greedy ==> (xrep_start(prog, s, wf, pc, pos, min, max, mode) matches RepNext::Go(
            e,
            Some(Choice::Rep(p, x, a)),
        ) ==> p == pc && x == e && xg_back_ok(s, wf, prog.utf, a, x)),
{
    let utf = prog.utf;
    let want = rep_want(min, max, mode);
    let t = take_xg(s, wf, utf, pos, want);
    lemma_take_xg_bounds(s, wf, utf, pos, want);
    if mode == RepeatMode::Greedy && t.0 >= min {
        let fl = take_xg(s, wf, utf, pos, min as nat).1;
        lemma_take_xg_prefix(s, wf, utf, pos, min as nat, want);
        lemma_take_xg_bounds(s, wf, utf, pos, min as nat);
        lemma_take_xg_bounds(s, wf, utf, pos, want);
        lemma_take_xg_split(s, wf, utf, pos, min as nat, want);
        lemma_take_xg_bnd(s, wf, utf, pos, min as nat);
        lemma_take_xg_bnd(s, wf, utf, fl, (want - min) as nat);
        if t.1 > fl {
            // The floor and the end are boundaries from `pos`, a start the
            // walk allows, so neither is inside a character.
            assert(start_ok(s, wf, utf, pos, pos));
            lemma_bnd_starts(s, wf, utf, pos, pos, fl);
            lemma_bnd_trans(s, wf, utf, pos, fl, t.1);
            lemma_bnd_starts(s, wf, utf, pos, pos, t.1);
            if utf {
                lemma_valid_prefix(s, wf, t.1);
            }
        }
    }
}

/// Boundaries compose: a boundary from a boundary from `a` is one from
/// `a`.
proof fn lemma_bnd_trans<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, a: int, b: int, c: int)
    requires
        is_bnd(s, wf, utf, a, b),
        is_bnd(s, wf, utf, b, c),
    ensures
        is_bnd(s, wf, utf, a, c),
    decreases b - a,
{
    if b > a {
        let e = cluster_end(s, wf, utf, a)->0;
        lemma_bnd_trans(s, wf, utf, e, b, c);
        lemma_bnd_ge(s, wf, utf, b, c);
        reveal_with_fuel(is_bnd, 2);
    }
}

/// A boundary from `a` is at or past `a`.
proof fn lemma_bnd_ge<U: CodeUnit>(s: Seq<U>, wf: int, utf: bool, a: int, b: int)
    requires
        is_bnd(s, wf, utf, a, b),
    ensures
        a <= b,
{
}

/// Every greedy choice point a `\X` repeat keeps after giving back meets
/// [`xg_back_ok`] again, when the one it gave back from did: the boundary
/// before a boundary is one, above the floor.
pub(crate) proof fn lemma_xrep_back_frame<U: CodeUnit>(prog: Program<U>, s: Seq<U>, wf: int, pc: int, pos: int, aux: int)
    requires
        xg_rep(prog, pc),
        prog.insts@[pc] matches Inst::RepeatOne { mode, .. } && mode == RepeatMode::Greedy,
        valid_from(s, wf, prog.utf),
        xg_back_ok(s, wf, prog.utf, aux, pos),
    ensures
        xrep_back(prog, s, wf, pc, pos, aux) matches RepNext::Go(b, c) && b == prev_bnd(s, wf, prog.utf, aux, pos) && aux <= b
            < pos && (c matches Some(Choice::Rep(p, x, a)) ==> p == pc && x == b && a == aux && xg_back_ok(s, wf, prog.utf, a, x)),
{
    let utf = prog.utf;
    let b = prev_bnd(s, wf, utf, aux, pos);
    lemma_xg_back_bnd(prog, s, wf, aux, pos);
    lemma_prev_bnd(s, wf, utf, aux, pos);
    if b > aux {
        // In the window cut at `pos`, valid from `wf`, the boundaries are
        // the window's, and the walk's lemmas place `b` at a character's
        // start.
        if utf {
            let t = s.subrange(0, pos);
            assert(t.subrange(wf, pos) =~= s.subrange(wf, pos));
            lemma_bnd_local(s, wf, pos, utf, aux, pos);
            lemma_bnd_local(s, wf, pos, utf, aux, b);
            assert(valid_from(t, wf, utf));
            assert(t[aux] == s[aux]);
            assert(start_ok(t, wf, utf, aux, aux));
            lemma_bnd_starts(t, wf, utf, aux, aux, b);
            assert(t[b] == s[b]);
            lemma_valid_prefix(t, wf, b);
            assert(t.subrange(wf, b) =~= s.subrange(wf, b));
        }
    }
}

// ---- A lazy repeat's skipped counts, with the window floor ----

/// `spec::lazy_skips` with the window floor `wf` (GB1 item 13): the `k`
/// next counts of the lazy repeat at `pc` from its frame `(pos, aux)`, each
/// taken by [`xrep_back`] with counts left after it and its continuation at
/// `pc + 2` ruled out (`spec::ruled_out`), and the frame after them; `None`
/// where one is not. For every repeat but a `\X` one it is `lazy_skips`
/// ([`lemma_xskips_plain`]).
pub(crate) open spec fn xlazy_skips<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    wf: int,
    pc: int,
    pos: int,
    aux: int,
    nr: int,
    ns: int,
    k: nat,
) -> Option<(int, int)>
    decreases k,
{
    if k == 0 {
        Some((pos, aux))
    } else {
        match xrep_back(prog, s, wf, pc, pos, aux) {
            RepNext::Go(e, Some(Choice::Rep(p2, e2, m))) => if p2 == pc && e2 == e && ruled_out(prog, s, pc + 2, e, nr, ns) {
                xlazy_skips(prog, s, wf, pc, e, m, nr, ns, (k - 1) as nat)
            } else {
                None
            },
            _ => None,
        }
    }
}

/// [`xlazy_skips`] is `spec::lazy_skips` for every repeat but a `\X` one.
pub(crate) proof fn lemma_xskips_plain<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    wf: int,
    pc: int,
    pos: int,
    aux: int,
    nr: int,
    ns: int,
    k: nat,
)
    requires
        !xg_rep(prog, pc),
    ensures
        xlazy_skips(prog, s, wf, pc, pos, aux, nr, ns, k) == lazy_skips(prog, s, pc, pos, aux, nr, ns, k),
    decreases k,
{
    if k > 0 {
        if let RepNext::Go(e, Some(Choice::Rep(_, _, m))) = rep_back(prog, s, pc, pos, aux) {
            lemma_xskips_plain(prog, s, wf, pc, e, m, nr, ns, (k - 1) as nat);
        }
    }
}

/// One more count skipped ([`xlazy_skips`]): the frame after `k` skipped
/// counts whose next count's continuation is ruled out too.
pub(crate) proof fn lemma_xskips_snoc<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    wf: int,
    pc: int,
    pos: int,
    aux: int,
    nr: int,
    ns: int,
    k: nat,
    e: int,
    m: int,
)
    requires
        xlazy_skips(prog, s, wf, pc, pos, aux, nr, ns, k) is Some,
        xrep_back(
            prog,
            s,
            wf,
            pc,
            (xlazy_skips(prog, s, wf, pc, pos, aux, nr, ns, k)->0).0,
            (xlazy_skips(prog, s, wf, pc, pos, aux, nr, ns, k)->0).1,
        ) == RepNext::Go(e, Some(Choice::Rep(pc, e, m))),
        ruled_out(prog, s, pc + 2, e, nr, ns),
    ensures
        xlazy_skips(prog, s, wf, pc, pos, aux, nr, ns, k + 1) == Some((e, m)),
    decreases k,
{
    if k == 0 {
        assert(xlazy_skips(prog, s, wf, pc, e, m, nr, ns, 0) == Some((e, m)));
    } else {
        if let RepNext::Go(e1, Some(Choice::Rep(_, _, m1))) = xrep_back(prog, s, wf, pc, pos, aux) {
            lemma_xskips_snoc(prog, s, wf, pc, e1, m1, nr, ns, (k - 1) as nat, e, m);
        }
    }
}

/// The counts left after skipped counts ([`xlazy_skips`]) are no more than
/// at the first frame: a count takes one, or none when the repeat is
/// unlimited.
pub(crate) proof fn lemma_xskips_aux<U: CodeUnit>(
    prog: Program<U>,
    s: Seq<U>,
    wf: int,
    pc: int,
    pos: int,
    aux: int,
    nr: int,
    ns: int,
    k: nat,
)
    requires
        xlazy_skips(prog, s, wf, pc, pos, aux, nr, ns, k) is Some,
        0 <= aux,
    ensures
        0 <= (xlazy_skips(prog, s, wf, pc, pos, aux, nr, ns, k)->0).1 <= aux,
    decreases k,
{
    if k > 0 {
        if let RepNext::Go(e, Some(Choice::Rep(_, _, m))) = xrep_back(prog, s, wf, pc, pos, aux) {
            lemma_xskips_aux(prog, s, wf, pc, e, m, nr, ns, (k - 1) as nat);
        }
    }
}

} // verus!
