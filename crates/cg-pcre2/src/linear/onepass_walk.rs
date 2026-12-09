//! The one-pass table answers as its NFA (OP1, verus/theorems/OP1.md
//! item 6).
//!
//! [`walk`] is the leftmost-first match of the NFA the table was built
//! from, anchored at a position: a depth-first, priority-ordered search
//! of the NFA's paths, each epsilon closure flattened into its items (a
//! state that consumes a unit, or the match) in priority order. That is
//! how a backtracking matcher explores the NFA.
//!
//! [`validated`] says that the table is the NFA's one-pass table: each
//! table state stands for one NFA state, its match is its closure's only
//! match, and the transition on each unit is the first item of the
//! closure that consumes it, every later such item going the same way,
//! winning over the match exactly when it comes after it.
//! [`lemma_steps_walk`] proves that such a table, run a unit at a time
//! ([`OnePass::steps`]), answers as [`walk`]; with `OnePass::search`'s
//! contract, so does the executor. The proof does not depend on how the
//! table was built. `onepass::build_table` proves [`validated`] of every
//! table it makes, and [`validate`] checks it in the tests, as the oracle
//! for that proof.

// Every `as` cast below is of a value Verus proves in range.
#![allow(clippy::cast_possible_truncation)]

use vstd::prelude::*;

use super::onepass::{DEAD, Node, OnePass};
// Read only by the specifications.
#[allow(unused_imports)]
use super::onepass::{
    LOOK_END, LOOK_END_LINE, LOOK_NOT_WORD, LOOK_START, LOOK_START_LINE, LOOK_WORD, Trans, WIDE,
};

verus! {

/// One item of an epsilon closure, with the slots and looks of the path
/// to it.
// Ghost: ordinary builds keep the type but erase the code that reads it.
#[allow(dead_code)]
pub(crate) ghost enum Item {
    /// NFA state `.0` consumes a unit.
    Consume(int, u32, u8),
    /// The match.
    Accept(u32, u8),
}

/// The matcher's bit for regex-automata's look `repr`.
pub(crate) open spec fn look_bit_spec(repr: u32) -> Option<u8> {
    if repr == 1 {
        Some(LOOK_START)
    } else if repr == 2 {
        Some(LOOK_END)
    } else if repr == 4 {
        Some(LOOK_START_LINE)
    } else if repr == 8 {
        Some(LOOK_END_LINE)
    } else if repr == 64 {
        Some(LOOK_WORD)
    } else if repr == 128 {
        Some(LOOK_NOT_WORD)
    } else {
        None
    }
}

/// The slots of a path through a capture of regex-automata's slot
/// `slot` (explicit slot `slot - 2`; group 0's are the match's), or
/// `None` past 32 explicit slots.
pub(crate) open spec fn capture_slots(slots: u32, slot: usize) -> Option<u32> {
    if slot < 2 {
        Some(slots)
    } else if slot - 2 < 32 {
        Some(slots | (1u32 << ((slot - 2) as u32)))
    } else {
        None
    }
}

/// The closure of NFA state `id`, reached with `slots` and `looks`, as
/// its items in priority order, or `None` where it is refused (a look the
/// matcher does not know, a slot past 32, or `fuel` epsilon steps deep).
pub(crate) open spec fn items(nodes: Seq<Node>, id: int, slots: u32, looks: u8, fuel: nat) -> Option<Seq<Item>>
    decreases fuel, 1nat, 0nat,
{
    if fuel == 0 || id < 0 || id >= nodes.len() {
        None
    } else {
        match nodes[id] {
            Node::Ranges(_) => Some(seq![Item::Consume(id, slots, looks)]),
            Node::Match => Some(seq![Item::Accept(slots, looks)]),
            Node::Fail => Some(seq![]),
            Node::Look(repr, next) => match look_bit_spec(repr) {
                Some(bit) => items(nodes, next as int, slots, looks | bit, (fuel - 1) as nat),
                None => None,
            },
            Node::Capture(slot, next) => match capture_slots(slots, slot) {
                Some(s) => items(nodes, next as int, s, looks, (fuel - 1) as nat),
                None => None,
            },
            Node::Union(alts) => items_alts(nodes, alts@, 0, slots, looks, fuel),
        }
    }
}

/// The items of the alternatives `alts[j..]`, in order, each a step deeper.
pub(crate) open spec fn items_alts(
    nodes: Seq<Node>,
    alts: Seq<usize>,
    j: int,
    slots: u32,
    looks: u8,
    fuel: nat,
) -> Option<Seq<Item>>
    decreases fuel, 0nat, alts.len() - j,
{
    if fuel == 0 {
        None
    } else if j < 0 || j >= alts.len() {
        Some(seq![])
    } else {
        match items(nodes, alts[j] as int, slots, looks, (fuel - 1) as nat) {
            Some(a) => match items_alts(nodes, alts, j + 1, slots, looks, fuel) {
                Some(b) => Some(a + b),
                None => None,
            },
            None => None,
        }
    }
}

/// The state the first of `ranges[j..]` that holds `b` goes to.
pub(crate) open spec fn cover(ranges: Seq<(u8, u8, usize)>, b: u8, j: int) -> Option<usize>
    decreases ranges.len() - j,
{
    if j < 0 || j >= ranges.len() {
        None
    } else if ranges[j].0 <= b && b <= ranges[j].1 {
        Some(ranges[j].2)
    } else {
        cover(ranges, b, j + 1)
    }
}

/// Where NFA state `id` goes on unit `b`, if it consumes it.
pub(crate) open spec fn covers(nodes: Seq<Node>, id: int, b: u8) -> Option<usize> {
    if 0 <= id < nodes.len() {
        match nodes[id] {
            Node::Ranges(list) => cover(list@, b, 0),
            _ => None,
        }
    } else {
        None
    }
}

/// The leftmost-first match from NFA state `id` at `at` with the path's
/// slots `path`: its end and slots. `fuel` bounds each closure's depth.
pub(crate) open spec fn walk(
    nodes: Seq<Node>,
    subject: Seq<u8>,
    newline: u8,
    id: int,
    at: int,
    path: Seq<usize>,
    fuel: nat,
) -> Option<(usize, Seq<usize>)>
    decreases subject.len() - at, 1nat, 0nat,
{
    if at < 0 || at > subject.len() {
        None
    } else {
        match items(nodes, id, 0, 0, fuel) {
            Some(list) => first(nodes, subject, newline, list, 0, at, path, fuel),
            None => None,
        }
    }
}

/// The first of the items `list[i..]` that leads to a match.
pub(crate) open spec fn first(
    nodes: Seq<Node>,
    subject: Seq<u8>,
    newline: u8,
    list: Seq<Item>,
    i: int,
    at: int,
    path: Seq<usize>,
    fuel: nat,
) -> Option<(usize, Seq<usize>)>
    decreases subject.len() - at, 0nat, list.len() - i,
{
    if i < 0 || i >= list.len() || at < 0 || at > subject.len() {
        None
    } else {
        match list[i] {
            Item::Accept(slots, looks) => if super::onepass::looks_spec(looks, subject, at, newline) {
                Some((at as usize, super::onepass::save_spec(path, slots, at as usize)))
            } else {
                first(nodes, subject, newline, list, i + 1, at, path, fuel)
            },
            Item::Consume(id, slots, looks) => {
                let next = if at < subject.len() {
                    covers(nodes, id, subject[at])
                } else {
                    None
                };
                match next {
                    Some(nx) => if super::onepass::looks_spec(looks, subject, at, newline) {
                        match walk(nodes, subject, newline, nx as int, at + 1, super::onepass::save_spec(path, slots, at as usize), fuel) {
                            Some(r) => Some(r),
                            None => first(nodes, subject, newline, list, i + 1, at, path, fuel),
                        }
                    } else {
                        first(nodes, subject, newline, list, i + 1, at, path, fuel)
                    },
                    None => first(nodes, subject, newline, list, i + 1, at, path, fuel),
                }
            },
        }
    }
}

/// The table's answer for a walk's: a match's end and its first `n` slots
/// over `out`; no match keeps the last one.
pub(crate) open spec fn combine(
    w: Option<(usize, Seq<usize>)>,
    n: int,
    found: Option<usize>,
    out: Seq<usize>,
) -> (Option<usize>, Seq<usize>) {
    match w {
        Some((e, p)) => (Some(e), Seq::new(out.len(), |k: int| if k < n { p[k] } else { out[k] })),
        None => (found, out),
    }
}

/// Item `i` of `list` consumes `b`.
pub(crate) open spec fn consumes(nodes: Seq<Node>, list: Seq<Item>, i: int, b: u8) -> bool {
    match list[i] {
        Item::Consume(id, _, _) => covers(nodes, id, b) is Some,
        Item::Accept(..) => false,
    }
}

/// Item `i` of `list` is the match.
pub(crate) open spec fn is_accept(list: Seq<Item>, i: int) -> bool {
    list[i] is Accept
}

/// [`row_ok`] for the first item `i` that consumes `b`: the transition
/// goes where it does, with its slots and looks, wins over the match
/// exactly when the match comes first, and every later item that consumes
/// `b` goes the same way.
pub(crate) open spec fn first_consumer_ok(nodes: Seq<Node>, ids: Seq<usize>, list: Seq<Item>, t: Trans, b: u8, i: int) -> bool {
    match list[i] {
        Item::Consume(id, slots, looks) => {
            &&& t.state != DEAD
            &&& (t.state as int) < ids.len()
            &&& covers(nodes, id, b) == Some(ids[t.state as int])
            &&& t.slots == slots
            &&& t.looks == looks
            &&& t.match_wins == (exists|a: int| 0 <= a < i && is_accept(list, a))
            &&& forall|j: int|
                i < j < list.len() && consumes(nodes, list, j, b) ==> match #[trigger] list[j] {
                    Item::Consume(id2, slots2, looks2) => covers(nodes, id2, b) == covers(nodes, id, b) && slots2 == slots
                        && looks2 == looks,
                    Item::Accept(..) => false,
                }
        },
        Item::Accept(..) => false,
    }
}

/// A table state's transition `t` on unit `b` agrees with its closure
/// `list`: no item consumes `b` and the transition is dead, or it is the
/// first item that does ([`first_consumer_ok`]).
pub(crate) open spec fn row_ok(nodes: Seq<Node>, ids: Seq<usize>, list: Seq<Item>, t: Trans, b: u8) -> bool {
    match first_consumer(nodes, list, b, 0) {
        Some(i) => first_consumer_ok(nodes, ids, list, t, b, i),
        None => t.state == DEAD,
    }
}

/// The first item of `list[i..]` that consumes `b`.
pub(crate) open spec fn first_consumer(nodes: Seq<Node>, list: Seq<Item>, b: u8, i: int) -> Option<int>
    decreases list.len() - i,
{
    if i < 0 || i >= list.len() {
        None
    } else if consumes(nodes, list, i, b) {
        Some(i)
    } else {
        first_consumer(nodes, list, b, i + 1)
    }
}

/// A table state's match agrees with its closure: the closure has at
/// most one match, and the state's match is it.
pub(crate) open spec fn accept_ok(op: &OnePass, list: Seq<Item>, d: int) -> bool {
    &&& forall|a: int, c: int| 0 <= a < c < list.len() && is_accept(list, a) ==> !is_accept(list, c)
    &&& match op.accept@[d] {
        Some(acc) => exists|a: int| 0 <= a < list.len() && #[trigger] list[a] == Item::Accept(acc.slots, acc.looks),
        None => forall|a: int| 0 <= a < list.len() ==> !is_accept(list, a),
    }
}

/// The table is the one-pass table of `nodes` from `start`, each state
/// but the dead one standing for NFA state `ids[state]`.
pub(crate) open spec fn validated(op: &OnePass, nodes: Seq<Node>, ids: Seq<usize>, start: int) -> bool {
    &&& op.wf()
    &&& ids.len() == op.accept@.len()
    &&& op.start.state != DEAD
    &&& ids[op.start.state as int] == start
    &&& op.accept@[DEAD as int] is None
    &&& forall|d: int| 0 < d < op.accept@.len() ==> #[trigger] state_ok(op, nodes, ids, d)
}

/// [`validated`] for table state `d`.
pub(crate) open spec fn state_ok(op: &OnePass, nodes: Seq<Node>, ids: Seq<usize>, d: int) -> bool {
    match items(nodes, ids[d] as int, 0, 0, nodes.len()) {
        Some(list) => {
            &&& accept_ok(op, list, d)
            &&& forall|b: u8|
                row_ok(nodes, ids, list, #[trigger] op.trans@[d * op.stride + op.classes[b as int] as int], b)
        },
        None => false,
    }
}

/// The match, if the first of `list[i..c]` that is one has its looks
/// hold at `at`.
pub(crate) open spec fn accept_upto(
    list: Seq<Item>,
    i: int,
    c: int,
    subject: Seq<u8>,
    newline: u8,
    at: int,
    path: Seq<usize>,
) -> Option<(usize, Seq<usize>)>
    decreases c - i,
{
    if i < 0 || i >= c || i >= list.len() {
        None
    } else {
        match list[i] {
            Item::Accept(slots, looks) => if super::onepass::looks_spec(looks, subject, at, newline) {
                Some((at as usize, super::onepass::save_spec(path, slots, at as usize)))
            } else {
                accept_upto(list, i + 1, c, subject, newline, at, path)
            },
            Item::Consume(..) => accept_upto(list, i + 1, c, subject, newline, at, path),
        }
    }
}

/// Item `j` leads to no match except as the match itself: it does not
/// consume `subject[at]`, or its looks fail, or nothing matches after it.
pub(crate) open spec fn fails(
    nodes: Seq<Node>,
    subject: Seq<u8>,
    newline: u8,
    list: Seq<Item>,
    j: int,
    at: int,
    path: Seq<usize>,
    fuel: nat,
) -> bool {
    match list[j] {
        Item::Consume(id, slots, looks) => {
            let next = if at < subject.len() {
                covers(nodes, id, subject[at])
            } else {
                None
            };
            match next {
                Some(nx) => !super::onepass::looks_spec(looks, subject, at, newline) || walk(
                    nodes,
                    subject,
                    newline,
                    nx as int,
                    at + 1,
                    super::onepass::save_spec(path, slots, at as usize),
                    fuel,
                ) is None,
                None => true,
            }
        },
        Item::Accept(..) => true,
    }
}

/// Where every item of `list[i..c]` [`fails`], the first that leads to a
/// match is the first match whose looks hold, else `first` from `c`.
proof fn lemma_upto(
    nodes: Seq<Node>,
    subject: Seq<u8>,
    newline: u8,
    list: Seq<Item>,
    i: int,
    c: int,
    at: int,
    path: Seq<usize>,
    fuel: nat,
)
    requires
        0 <= i <= c <= list.len(),
        0 <= at <= subject.len(),
        forall|j: int| i <= j < c ==> #[trigger] fails(nodes, subject, newline, list, j, at, path, fuel),
    ensures
        first(nodes, subject, newline, list, i, at, path, fuel) == match accept_upto(list, i, c, subject, newline, at, path) {
            Some(r) => Some(r),
            None => first(nodes, subject, newline, list, c, at, path, fuel),
        },
    decreases c - i,
{
    if i < c {
        assert(fails(nodes, subject, newline, list, i, at, path, fuel));
        lemma_upto(nodes, subject, newline, list, i + 1, c, at, path, fuel);
    }
}

/// `accept_upto` over a stretch with no match.
proof fn lemma_upto_none(list: Seq<Item>, i: int, c: int, subject: Seq<u8>, newline: u8, at: int, path: Seq<usize>)
    requires
        0 <= i <= c <= list.len(),
        forall|a: int| i <= a < c ==> !is_accept(list, a),
    ensures
        accept_upto(list, i, c, subject, newline, at, path) is None,
    decreases c - i,
{
    if i < c {
        assert(!is_accept(list, i));
        lemma_upto_none(list, i + 1, c, subject, newline, at, path);
    }
}

/// `accept_upto` over a stretch with one match, at `a`.
proof fn lemma_upto_one(
    list: Seq<Item>,
    i: int,
    c: int,
    a: int,
    subject: Seq<u8>,
    newline: u8,
    at: int,
    path: Seq<usize>,
)
    requires
        0 <= i <= a < c <= list.len(),
        is_accept(list, a),
        forall|x: int| i <= x < c && x != a ==> !is_accept(list, x),
    ensures
        accept_upto(list, i, c, subject, newline, at, path) == match list[a] {
            Item::Accept(slots, looks) => if super::onepass::looks_spec(looks, subject, at, newline) {
                Some((at as usize, super::onepass::save_spec(path, slots, at as usize)))
            } else {
                None
            },
            Item::Consume(..) => None,
        },
    decreases c - i,
{
    if i < a {
        assert(!is_accept(list, i));
        lemma_upto_one(list, i + 1, c, a, subject, newline, at, path);
    } else {
        lemma_upto_none(list, i + 1, c, subject, newline, at, path);
    }
}

/// No slot is saved by an empty mask.
proof fn lemma_save_none(path: Seq<usize>, at: usize)
    requires
        path.len() <= WIDE,
    ensures
        super::onepass::save_spec(path, 0, at) == path,
{
    assert forall|j: int| 0 <= j < path.len() implies #[trigger] super::onepass::save_spec(path, 0, at)[j] == path[j] by {
        let jj = j as u32;
        assert((0u32 >> jj) & 1u32 == 0u32) by (bit_vector);
    }
    assert(super::onepass::save_spec(path, 0, at) =~= path);
}

/// A match's record is the walk's slots, over `out`.
proof fn lemma_record(path: Seq<usize>, n: int, mask: u32, at: usize, found: Option<usize>, out: Seq<usize>)
    requires
        out.len() <= WIDE,
        n <= path.len(),
    ensures
        (Some(at), super::onepass::record_spec(path, n, mask, at, out)) == combine(Some((at, super::onepass::save_spec(path, mask, at))), n, found, out),
{
    let r = super::onepass::record_spec(path, n, mask, at, out);
    let w = combine(Some((at, super::onepass::save_spec(path, mask, at))), n, found, out).1;
    assert forall|k: int| 0 <= k < out.len() implies #[trigger] r[k] == w[k] by {
        let kk = k as u32;
        assert((mask & (1u32 << kk) != 0) == ((mask >> kk) & 1u32 == 1u32)) by (bit_vector)
            requires
                kk < 32,
        ;
    }
    assert(r =~= w);
}

/// `first_consumer` finds the first item of `list[i..]` that consumes `b`.
pub(crate) proof fn lemma_first_consumer(nodes: Seq<Node>, list: Seq<Item>, b: u8, i: int)
    requires
        0 <= i <= list.len(),
    ensures
        match first_consumer(nodes, list, b, i) {
            Some(c) => i <= c < list.len() && consumes(nodes, list, c, b) && forall|j: int|
                i <= j < c ==> !#[trigger] consumes(nodes, list, j, b),
            None => forall|j: int| i <= j < list.len() ==> !#[trigger] consumes(nodes, list, j, b),
        },
    decreases list.len() - i,
{
    if i < list.len() && !consumes(nodes, list, i, b) {
        lemma_first_consumer(nodes, list, b, i + 1);
    }
}

/// The closure's match result at `at`: the state's match, if its looks
/// hold.
pub(crate) open spec fn accept_result(
    op: &OnePass,
    d: int,
    subject: Seq<u8>,
    at: int,
    path: Seq<usize>,
) -> Option<(usize, Seq<usize>)> {
    match op.accept@[d] {
        Some(acc) => if super::onepass::looks_spec(acc.looks, subject, at, op.newline) {
            Some((at as usize, super::onepass::save_spec(path, acc.slots, at as usize)))
        } else {
            None
        },
        None => None,
    }
}

/// Over `list[i..c]`, `accept_upto` is the state's match when that is in
/// the stretch, and none otherwise.
proof fn lemma_upto_state(
    op: &OnePass,
    list: Seq<Item>,
    d: int,
    i: int,
    c: int,
    subject: Seq<u8>,
    at: int,
    path: Seq<usize>,
) -> (a: Option<int>)
    requires
        0 <= d < op.accept@.len(),
        accept_ok(op, list, d),
        0 <= i <= c <= list.len(),
    ensures
        match a {
            Some(x) => 0 <= x < list.len() && is_accept(list, x),
            None => forall|x: int| 0 <= x < list.len() ==> !is_accept(list, x),
        },
        op.accept@[d] is Some <==> a is Some,
        accept_upto(list, i, c, subject, op.newline, at, path) == if a matches Some(x) && i <= x < c {
            accept_result(op, d, subject, at, path)
        } else {
            None
        },
{
    match op.accept@[d] {
        Some(acc) => {
            let x = choose|x: int| 0 <= x < list.len() && #[trigger] list[x] == Item::Accept(acc.slots, acc.looks);
            assert(is_accept(list, x));
            assert forall|y: int| 0 <= y < list.len() && y != x implies !is_accept(list, y) by {
                if y < x {
                    if is_accept(list, y) {
                        assert(!is_accept(list, x));
                    }
                } else {
                    assert(!is_accept(list, y));
                }
            }
            if i <= x < c {
                lemma_upto_one(list, i, c, x, subject, op.newline, at, path);
            } else {
                lemma_upto_none(list, i, c, subject, op.newline, at, path);
            }
            Some(x)
        },
        None => {
            lemma_upto_none(list, i, c, subject, op.newline, at, path);
            None
        },
    }
}

/// A validated table run a unit at a time from state `d` at `at`
/// ([`OnePass::steps`]) answers as the NFA's leftmost-first walk from the
/// NFA state `d` stands for, or keeps the last match where there is none
/// (from the dead state, none).
pub(crate) proof fn lemma_steps_walk(
    op: &OnePass,
    nodes: Seq<Node>,
    ids: Seq<usize>,
    start: int,
    subject: Seq<u8>,
    d: int,
    at: int,
    path: Seq<usize>,
    found: Option<usize>,
    out: Seq<usize>,
)
    requires
        validated(op, nodes, ids, start),
        0 <= d < op.accept@.len(),
        0 <= at <= subject.len(),
        path.len() <= WIDE,
        out.len() <= WIDE,
        op.slots <= path.len(),
    ensures
        op.steps(subject, d, at, path, found, out) == combine(
            if d == DEAD as int {
                None
            } else {
                walk(nodes, subject, op.newline, ids[d] as int, at, path, nodes.len())
            },
            op.slots as int,
            found,
            out,
        ),
    decreases subject.len() - at,
{
    let len = subject.len() as int;
    let nl = op.newline;
    let fuel = nodes.len();
    let n = op.slots as int;
    if d == DEAD as int {
        return;
    }
    assert(state_ok(op, nodes, ids, d));
    let list = items(nodes, ids[d] as int, 0, 0, fuel).unwrap();
    let w = walk(nodes, subject, nl, ids[d] as int, at, path, fuel);
    assert(w == first(nodes, subject, nl, list, 0, at, path, fuel));
    let accr = accept_result(op, d, subject, at, path);
    if at >= len {
        assert forall|j: int| 0 <= j < list.len() implies #[trigger] fails(nodes, subject, nl, list, j, at, path, fuel) by {}
        lemma_upto(nodes, subject, nl, list, 0, list.len() as int, at, path, fuel);
        let a = lemma_upto_state(op, list, d, 0, list.len() as int, subject, at, path);
        assert(w == accr);
        if let Some(acc) = op.accept@[d] {
            lemma_record(path, n, acc.slots, len as usize, found, out);
        }
        return;
    }
    let b = subject[at];
    let t = op.trans@[d * op.stride + op.classes[b as int] as int];
    assert(row_ok(nodes, ids, list, t, b));
    lemma_first_consumer(nodes, list, b, 0);
    // The state's match, and what the step records.
    let rec = op.records(d) && match op.accept@[d] {
        Some(a) => super::onepass::looks_spec(a.looks, subject, at, nl),
        None => false,
    };
    assert(rec == accr is Some);
    let (found1, out1) = if rec {
        (Some(at as usize), super::onepass::record_spec(path, n, op.accept@[d].unwrap().slots, at as usize, out))
    } else {
        (found, out)
    };
    if rec {
        lemma_record(path, n, op.accept@[d].unwrap().slots, at as usize, found, out);
    }
    assert((found1, out1) == combine(accr, n, found, out));
    assert(forall|k: int| n <= k < out.len() ==> out1[k] == out[k]);
    assert(op.trans@[d * op.stride + op.classes[b as int] as int] == t);
    match first_consumer(nodes, list, b, 0) {
        None => {
            assert forall|j: int| 0 <= j < list.len() implies #[trigger] fails(nodes, subject, nl, list, j, at, path, fuel) by {
                assert(!consumes(nodes, list, j, b));
            }
            lemma_upto(nodes, subject, nl, list, 0, list.len() as int, at, path, fuel);
            let a = lemma_upto_state(op, list, d, 0, list.len() as int, subject, at, path);
            assert(w == accr);
            assert(t.state == DEAD);
            let p1 = if t.slots != 0 {
                super::onepass::save_spec(path, t.slots, at as usize)
            } else {
                path
            };
            lemma_steps_walk(op, nodes, ids, start, subject, DEAD as int, at + 1, p1, found1, out1);
        },
        Some(c) => {
            assert(first_consumer_ok(nodes, ids, list, t, b, c));
            let (id, slots, looks) = match list[c] {
                Item::Consume(id, slots, looks) => (id, slots, looks),
                Item::Accept(..) => (0, 0, 0),
            };
            let nx = ids[t.state as int];
            let p1 = super::onepass::save_spec(path, slots, at as usize);
            assert forall|j: int| 0 <= j < c implies #[trigger] fails(nodes, subject, nl, list, j, at, path, fuel) by {
                assert(!consumes(nodes, list, j, b));
            }
            lemma_upto(nodes, subject, nl, list, 0, c, at, path, fuel);
            let a = lemma_upto_state(op, list, d, 0, c, subject, at, path);
            let a2 = lemma_upto_state(op, list, d, c + 1, list.len() as int, subject, at, path);
            assert(t.match_wins == (a matches Some(x) && x < c)) by {
                if let Some(x) = a {
                    if x > c {
                        assert forall|y: int| 0 <= y < c implies !is_accept(list, y) by {
                            assert(y != x);
                        }
                    }
                    assert(x != c);
                }
            }
            let inner = walk(nodes, subject, nl, nx as int, at + 1, p1, fuel);
            // The later items that consume `b` go where item `c` does.
            assert forall|j: int| c < j < list.len() && (!super::onepass::looks_spec(looks, subject, at, nl) || inner is None) implies #[trigger] fails(
                nodes,
                subject,
                nl,
                list,
                j,
                at,
                path,
                fuel,
            ) by {
                if consumes(nodes, list, j, b) {
                    assert(list[j] is Consume);
                }
            }
            if !super::onepass::looks_spec(looks, subject, at, nl) || inner is None {
                lemma_upto(nodes, subject, nl, list, c + 1, list.len() as int, at, path, fuel);
            }
            if t.looks == 0 {
                super::onepass::lemma_no_looks(subject, at, nl);
            }
            if t.slots == 0 {
                lemma_save_none(path, at as usize);
            }
            lemma_steps_walk(op, nodes, ids, start, subject, t.state as int, at + 1, p1, found1, out1);
        },
    }
}

/// A closure item, as [`closure`] finds it.
// Its slots and looks are read only by `validate`, which only the tests call.
#[derive(Clone, Copy)]
#[verifier::allow(autoderive_clone_without_spec)]
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) enum XItem {
    Consume(usize, u32, u8),
    Accept(u32, u8),
}

pub(crate) open spec fn xview(x: XItem) -> Item {
    match x {
        XItem::Consume(id, s, l) => Item::Consume(id as int, s, l),
        XItem::Accept(s, l) => Item::Accept(s, l),
    }
}

pub(crate) open spec fn xviews(v: Seq<XItem>) -> Seq<Item> {
    v.map_values(|x: XItem| xview(x))
}

/// The items of the closures of the frames on a stack, top (last) first.
pub(crate) open spec fn stack_items(nodes: Seq<Node>, s: Seq<(usize, u32, u8, usize)>) -> Option<Seq<Item>>
    decreases s.len(),
{
    if s.len() == 0 {
        Some(seq![])
    } else {
        let f = s.last();
        match items(nodes, f.0 as int, f.1, f.2, f.3 as nat) {
            Some(a) => match stack_items(nodes, s.drop_last()) {
                Some(b) => Some(a + b),
                None => None,
            },
            None => None,
        }
    }
}

/// `out` followed by `rest`, if there is a rest.
pub(crate) open spec fn then(out: Seq<Item>, rest: Option<Seq<Item>>) -> Option<Seq<Item>> {
    match rest {
        Some(r) => Some(out + r),
        None => None,
    }
}

/// The most rounds of one closure.
const CLOSURE_ROUNDS: usize = 1 << 14;

/// The closure of NFA state `id`: [`items`] with a step budget of the
/// NFA's size, found with a stack; `None` where `items` refuses or past
/// [`CLOSURE_ROUNDS`].
pub(crate) fn closure(nodes: &[Node], id: usize) -> (r: Option<Vec<XItem>>)
    ensures
        r matches Some(v) ==> items(nodes@, id as int, 0, 0, nodes@.len()) == Some(xviews(v@)),
{
    let mut out: Vec<XItem> = Vec::new();
    let mut stack: Vec<(usize, u32, u8, usize)> = Vec::new();
    stack.push((id, 0, 0, nodes.len()));
    proof {
        assert(stack@.drop_last() =~= Seq::<(usize, u32, u8, usize)>::empty());
        assert(stack_items(nodes@, stack@.drop_last()) == Some(Seq::<Item>::empty()));
        assert(xviews(out@) =~= Seq::<Item>::empty());
        let a = items(nodes@, id as int, 0, 0, nodes@.len());
        if let Some(x) = a {
            assert(x + Seq::<Item>::empty() =~= x);
            assert(Seq::<Item>::empty() + x =~= x);
        }
    }
    let mut rounds: usize = 0;
    while rounds < CLOSURE_ROUNDS
        invariant
            items(nodes@, id as int, 0, 0, nodes@.len()) == then(xviews(out@), stack_items(nodes@, stack@)),
        decreases CLOSURE_ROUNDS - rounds,
    {
        rounds += 1;
        let ghost before = stack@;
        let (nid, slots, looks, fuel) = match stack.pop() {
            Some(f) => f,
            None => {
                proof {
                    assert(xviews(out@) + seq![] =~= xviews(out@));
                }
                return Some(out);
            },
        };
        proof {
            assert(stack@ == before.drop_last());
            assert(before.last() == (nid, slots, looks, fuel));
        }
        if fuel == 0 || nid >= nodes.len() {
            return None;
        }
        let ghost rest = stack_items(nodes@, stack@);
        let ghost mine = items(nodes@, nid as int, slots, looks, fuel as nat);
        match &nodes[nid] {
            Node::Ranges(_) => {
                let ghost o = xviews(out@);
                out.push(XItem::Consume(nid, slots, looks));
                proof {
                    assert(xviews(out@) =~= o.push(Item::Consume(nid as int, slots, looks)));
                    if let Some(r) = rest {
                        assert(o + (seq![Item::Consume(nid as int, slots, looks)] + r) =~= xviews(out@) + r);
                    }
                }
            },
            Node::Match => {
                let ghost o = xviews(out@);
                out.push(XItem::Accept(slots, looks));
                proof {
                    assert(xviews(out@) =~= o.push(Item::Accept(slots, looks)));
                    if let Some(r) = rest {
                        assert(o + (seq![Item::Accept(slots, looks)] + r) =~= xviews(out@) + r);
                    }
                }
            },
            Node::Fail => {
                proof {
                    if let Some(r) = rest {
                        assert(seq![] + r =~= r);
                    }
                }
            },
            Node::Look(repr, next) => {
                let bit = super::onepass::look_bit(*repr)?;
                stack.push((*next, slots, looks | bit, fuel - 1));
                proof {
                    assert(stack@.drop_last() == before.drop_last());
                }
            },
            Node::Capture(slot, next) => {
                let s = if *slot < 2 {
                    slots
                } else if *slot - 2 < 32 {
                    slots | (1u32 << ((*slot - 2) as u32))
                } else {
                    return None;
                };
                stack.push((*next, s, looks, fuel - 1));
                proof {
                    assert(stack@.drop_last() == before.drop_last());
                }
            },
            Node::Union(alts) => {
                let ghost base = stack@;
                let mut j = alts.len();
                proof {
                    if let Some(r) = rest {
                        assert(Seq::<Item>::empty() + r =~= r);
                    }
                }
                while j > 0
                    invariant
                        j <= alts@.len(),
                        fuel > 0,
                        stack_items(nodes@, base) == rest,
                        stack_items(nodes@, stack@) == match items_alts(nodes@, alts@, j as int, slots, looks, fuel as nat) {
                            Some(a) => then(a, rest),
                            None => None,
                        },
                    decreases j,
                {
                    let ghost old_stack = stack@;
                    j -= 1;
                    stack.push((alts[j], slots, looks, fuel - 1));
                    proof {
                        assert(stack@.drop_last() == old_stack);
                        let x = items(nodes@, alts@[j as int] as int, slots, looks, (fuel - 1) as nat);
                        let z = items_alts(nodes@, alts@, j + 1, slots, looks, fuel as nat);
                        if let (Some(xx), Some(zz), Some(rr)) = (x, z, rest) {
                            assert(xx + (zz + rr) =~= (xx + zz) + rr);
                        }
                    }
                }
            },
        }
    }
    None
}

/// `first_consumer` from `i` is `c` where `c` consumes `b` and nothing
/// in `i..c` does.
proof fn lemma_first_consumer_is(nodes: Seq<Node>, list: Seq<Item>, b: u8, i: int, c: int)
    requires
        0 <= i <= c < list.len(),
        consumes(nodes, list, c, b),
        forall|j: int| i <= j < c ==> !#[trigger] consumes(nodes, list, j, b),
    ensures
        first_consumer(nodes, list, b, i) == Some(c),
    decreases c - i,
{
    if i < c {
        assert(!consumes(nodes, list, i, b));
        lemma_first_consumer_is(nodes, list, b, i + 1, c);
    }
}

/// `first_consumer` from `i` is none where nothing from `i` consumes `b`.
proof fn lemma_first_consumer_none(nodes: Seq<Node>, list: Seq<Item>, b: u8, i: int)
    requires
        0 <= i <= list.len(),
        forall|j: int| i <= j < list.len() ==> !#[trigger] consumes(nodes, list, j, b),
    ensures
        first_consumer(nodes, list, b, i) is None,
    decreases list.len() - i,
{
    if i < list.len() {
        assert(!consumes(nodes, list, i, b));
        lemma_first_consumer_none(nodes, list, b, i + 1);
    }
}

/// [`cover`], computed.
fn cover_of(ranges: &[(u8, u8, usize)], b: u8) -> (r: Option<usize>)
    ensures
        r == cover(ranges@, b, 0),
{
    let mut j: usize = 0;
    while j < ranges.len()
        invariant
            j <= ranges@.len(),
            cover(ranges@, b, 0) == cover(ranges@, b, j as int),
        decreases ranges@.len() - j,
    {
        let (lo, hi, next) = ranges[j];
        if lo <= b && b <= hi {
            return Some(next);
        }
        j += 1;
    }
    None
}

/// [`covers`], computed.
fn covers_of(nodes: &[Node], id: usize, b: u8) -> (r: Option<usize>)
    ensures
        r == covers(nodes@, id as int, b),
{
    if id >= nodes.len() {
        return None;
    }
    match &nodes[id] {
        Node::Ranges(list) => cover_of(list, b),
        _ => None,
    }
}

/// The first `k` items of closure `l` on unit `u`, as [`sweep`] records
/// them: `fst[u]` is the first item that consumes `u` (`usize::MAX` for
/// none) and `nxt[u]` where it goes, and every later item before `k` that
/// consumes `u` goes there too, with the same slots and looks.
pub(crate) open spec fn swept(nodes: Seq<Node>, l: Seq<Item>, fst: Seq<usize>, nxt: Seq<usize>, u: u8, k: int) -> bool {
    let f = fst[u as int];
    if f == usize::MAX {
        forall|j: int| 0 <= j < k ==> !#[trigger] consumes(nodes, l, j, u)
    } else {
        &&& f < k
        &&& match l[f as int] {
            Item::Consume(id, slots, looks) => {
                &&& covers(nodes, id, u) == Some(nxt[u as int])
                &&& forall|j: int| 0 <= j < f ==> !#[trigger] consumes(nodes, l, j, u)
                &&& forall|m: int|
                    f < m < k && consumes(nodes, l, m, u) ==> match #[trigger] l[m] {
                        Item::Consume(id2, slots2, looks2) => covers(nodes, id2, u) == Some(nxt[u as int]) && slots2 == slots
                            && looks2 == looks,
                        Item::Accept(..) => false,
                    }
            },
            Item::Accept(..) => false,
        }
    }
}

/// Each unit's first consuming item in closure `list` and where it goes,
/// from one sweep of each item's ranges, or `None` where a later item
/// that consumes a unit goes another way. `mark[u]` is the item whose
/// cover of `u` is known: its first range holding `u` gives it, as
/// [`cover`] takes.
#[cfg_attr(not(test), allow(dead_code))]
fn sweep(nodes: &[Node], list: &[XItem]) -> (r: Option<([usize; 256], [usize; 256])>)
    ensures
        r matches Some((fst, nxt)) ==> forall|u: u8| #[trigger] swept(nodes@, xviews(list@), fst@, nxt@, u, list@.len() as int),
{
    let ghost l = xviews(list@);
    let n = list.len();
    let mut fst = [usize::MAX; 256];
    let mut nxt = [0usize; 256];
    let mut mark = [usize::MAX; 256];
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n == list@.len(),
            l == xviews(list@),
            forall|u: u8| #[trigger] swept(nodes@, l, fst@, nxt@, u, k as int),
            forall|u: u8| #[trigger] mark@[u as int] == usize::MAX || mark@[u as int] < k,
        decreases n - k,
    {
        proof {
            assert(l[k as int] == xview(list@[k as int]));
        }
        if let XItem::Consume(id, s2, l2) = list[k] {
            if id < nodes.len() {
                if let Node::Ranges(ranges) = &nodes[id] {
                    let mut j: usize = 0;
                    while j < ranges.len()
                        invariant
                            k < n == list@.len(),
                            l == xviews(list@),
                            l[k as int] == Item::Consume(id as int, s2, l2),
                            forall|u: u8| covers(nodes@, id as int, u) == #[trigger] cover(ranges@, u, 0),
                            j <= ranges@.len(),
                            forall|u: u8|
                                if #[trigger] mark@[u as int] == k {
                                    swept(nodes@, l, fst@, nxt@, u, k + 1)
                                } else {
                                    &&& swept(nodes@, l, fst@, nxt@, u, k as int)
                                    &&& (mark@[u as int] == usize::MAX || mark@[u as int] < k)
                                    &&& cover(ranges@, u, 0) == cover(ranges@, u, j as int)
                                },
                        decreases ranges@.len() - j,
                    {
                        let (lo, hi, to) = ranges[j];
                        let mut v = lo as usize;
                        while v <= hi as usize
                            invariant
                                k < n == list@.len(),
                                l == xviews(list@),
                                l[k as int] == Item::Consume(id as int, s2, l2),
                                forall|u: u8| covers(nodes@, id as int, u) == #[trigger] cover(ranges@, u, 0),
                                j < ranges@.len(),
                                ranges@[j as int] == (lo, hi, to),
                                lo as usize <= v <= 256,
                                forall|u: u8|
                                    if #[trigger] mark@[u as int] == k {
                                        swept(nodes@, l, fst@, nxt@, u, k + 1)
                                    } else {
                                        &&& swept(nodes@, l, fst@, nxt@, u, k as int)
                                        &&& (mark@[u as int] == usize::MAX || mark@[u as int] < k)
                                        &&& cover(ranges@, u, 0) == cover(ranges@, u, j as int)
                                        &&& !(lo as usize <= u as usize && (u as usize) < v)
                                    },
                            decreases hi as usize + 1 - v,
                        {
                            let ghost w = v as u8;
                            proof {
                                assert(w as usize == v);
                                assert(mark@[w as int] == k || swept(nodes@, l, fst@, nxt@, w, k as int));
                            }
                            if mark[v] != k {
                                proof {
                                    assert(cover(ranges@, w, j as int) == Some(to));
                                    assert(covers(nodes@, id as int, w) == Some(to));
                                    assert(consumes(nodes@, l, k as int, w));
                                }
                                let ghost fst0 = fst@;
                                let ghost nxt0 = nxt@;
                                let ghost mark0 = mark@;
                                mark[v] = k;
                                if fst[v] == usize::MAX {
                                    fst[v] = k;
                                    nxt[v] = to;
                                } else {
                                    let same = match list[fst[v]] {
                                        XItem::Consume(_, s, lk) => to == nxt[v] && s2 == s && l2 == lk,
                                        XItem::Accept(..) => false,
                                    };
                                    if !same {
                                        return None;
                                    }
                                    proof {
                                        assert(l[fst@[v as int] as int] == xview(list@[fst@[v as int] as int]));
                                    }
                                }
                                proof {
                                    assert(swept(nodes@, l, fst@, nxt@, w, k + 1));
                                    assert forall|u: u8|
                                        if #[trigger] mark@[u as int] == k {
                                            swept(nodes@, l, fst@, nxt@, u, k + 1)
                                        } else {
                                            &&& swept(nodes@, l, fst@, nxt@, u, k as int)
                                            &&& (mark@[u as int] == usize::MAX || mark@[u as int] < k)
                                            &&& cover(ranges@, u, 0) == cover(ranges@, u, j as int)
                                            &&& !(lo as usize <= u as usize && (u as usize) < v + 1)
                                        } by {
                                        if u != w {
                                            assert(mark@[u as int] == mark0[u as int]);
                                            assert(fst@[u as int] == fst0[u as int]);
                                            assert(nxt@[u as int] == nxt0[u as int]);
                                            assert(swept(nodes@, l, fst0, nxt0, u, k as int) ==> swept(nodes@, l, fst@, nxt@, u, k as int));
                                            assert(swept(nodes@, l, fst0, nxt0, u, k + 1) ==> swept(nodes@, l, fst@, nxt@, u, k + 1));
                                        }
                                    }
                                }
                            }
                            v += 1;
                        }
                        proof {
                            assert forall|u: u8|
                                #[trigger] mark@[u as int] != k implies cover(ranges@, u, j as int) == cover(ranges@, u, j + 1) by {
                                assert(!(lo <= u && u <= hi));
                            }
                        }
                        j += 1;
                    }
                    proof {
                        assert forall|u: u8| #[trigger] mark@[u as int] != k implies !consumes(nodes@, l, k as int, u) by {
                            assert(cover(ranges@, u, j as int) is None);
                        }
                    }
                }
            }
        }
        proof {
            assert forall|u: u8| #[trigger] swept(nodes@, l, fst@, nxt@, u, k + 1) by {
                if mark@[u as int] != k {
                    assert(swept(nodes@, l, fst@, nxt@, u, k as int));
                    assert(!consumes(nodes@, l, k as int, u));
                }
            }
        }
        k += 1;
    }
    Some((fst, nxt))
}

/// [`state_ok`]'s conditions for table state `d` with closure `list`,
/// checked.
#[cfg_attr(not(test), allow(dead_code))]
fn state_check(op: &OnePass, nodes: &[Node], ids: &[usize], d: usize, list: &[XItem]) -> (r: bool)
    requires
        op.wf(),
        0 < d < op.accept@.len(),
        ids@.len() == op.accept@.len(),
    ensures
        r ==> accept_ok(op, xviews(list@), d as int),
        r ==> forall|b: u8|
            row_ok(
                nodes@,
                ids@,
                xviews(list@),
                #[trigger] op.trans@[d * op.stride + op.classes[b as int] as int],
                b,
            ),
{
    let ghost l = xviews(list@);
    let n = list.len();
    // The match: at most one, and the state's.
    let mut acc: Option<usize> = None;
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n == list@.len(),
            l == xviews(list@),
            l.len() == n,
            match acc {
                Some(x) => x < i && is_accept(l, x as int) && forall|y: int| 0 <= y < i && y != x ==> !is_accept(l, y),
                None => forall|y: int| 0 <= y < i ==> !is_accept(l, y),
            },
        decreases n - i,
    {
        if let XItem::Accept(..) = list[i] {
            if acc.is_some() {
                return false;
            }
            acc = Some(i);
        }
        i += 1;
    }
    match (op.accept[d], acc) {
        (Some(a), Some(x)) => {
            match list[x] {
                XItem::Accept(s, lk) => if s != a.slots || lk != a.looks {
                    return false;
                },
                XItem::Consume(..) => return false,
            }
            proof {
                assert(l[x as int] == Item::Accept(a.slots, a.looks));
            }
        },
        (None, None) => {},
        _ => return false,
    }
    proof {
        assert forall|a: int, c: int| 0 <= a < c < l.len() && is_accept(l, a) implies !is_accept(l, c) by {}
    }
    // The row, a unit at a time.
    let ghost states = op.accept@.len();
    proof {
        assert(d * op.stride <= states * op.stride) by (nonlinear_arith)
            requires
                d < states,
        ;
    }
    let row = d * op.stride;
    let (fst, nxt) = match sweep(nodes, list) {
        Some(x) => x,
        None => return false,
    };
    let mut b: u32 = 0;
    while b < 256
        invariant
            forall|u: u8| #[trigger] swept(nodes@, l, fst@, nxt@, u, n as int),
            b <= 256,
            op.wf(),
            0 < d < op.accept@.len(),
            states == op.accept@.len(),
            ids@.len() == states,
            row == d * op.stride,
            l == xviews(list@),
            l.len() == n,
            n == list@.len(),
            match acc {
                Some(x) => x < n && is_accept(l, x as int) && forall|y: int| 0 <= y < n && y != x ==> !is_accept(l, y),
                None => forall|y: int| 0 <= y < n ==> !is_accept(l, y),
            },
            forall|u: u8| (u as u32) < b ==> row_ok(nodes@, ids@, l, #[trigger] op.trans@[d * op.stride + op.classes[u as int] as int], u),
        decreases 256 - b,
    {
        let u = b as u8;
        let c = op.classes[u as usize] as usize;
        proof {
            super::onepass::lemma_row(d as int, c as int, op.stride as int, states as int);
            assert(swept(nodes@, l, fst@, nxt@, u, n as int));
        }
        let t = op.trans[row + c];
        // The first item that consumes `u`, from the sweep.
        let first: Option<(usize, usize)> = if fst[u as usize] == usize::MAX {
            None
        } else {
            Some((fst[u as usize], nxt[u as usize]))
        };
        match first {
            None => {
                proof {
                    lemma_first_consumer_none(nodes@, l, u, 0);
                }
                if t.state != DEAD {
                    return false;
                }
            },
            Some((fc, nx)) => {
                proof {
                    lemma_first_consumer_is(nodes@, l, u, 0, fc as int);
                }
                let (slots, looks) = match list[fc] {
                    XItem::Consume(_, s, lk) => (s, lk),
                    XItem::Accept(..) => return false,
                };
                if t.state == DEAD || t.state as usize >= ids.len() || ids[t.state as usize] != nx || t.slots != slots
                    || t.looks != looks {
                    return false;
                }
                let wins = match acc {
                    Some(x) => x < fc,
                    None => false,
                };
                if t.match_wins != wins {
                    return false;
                }
                proof {
                    if let Some(x) = acc {
                        if x < fc {
                            assert(is_accept(l, x as int));
                        } else {
                            assert forall|a: int| 0 <= a < fc implies !is_accept(l, a) by {
                                assert(a != x);
                            }
                        }
                    }
                }
            },
        }
        b += 1;
    }
    proof {
        assert forall|u: u8| row_ok(nodes@, ids@, l, #[trigger] op.trans@[d * op.stride + op.classes[u as int] as int], u) by {
            assert((u as u32) < b);
        }
    }
    true
}

/// [`validated`], checked: the table is `nodes`'s one-pass table from
/// `start`, its states standing for the NFA states `ids`.
/// `build_table` proves this of every table it makes; only the tests call
/// it, as the oracle for that proof.
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) fn validate(op: &OnePass, nodes: &[Node], ids: &[usize], start: usize) -> (r: bool)
    requires
        op.wf(),
    ensures
        r ==> validated(op, nodes@, ids@, start as int),
{
    let states = op.accept.len();
    if ids.len() != states {
        return false;
    }
    let s0 = op.start.state as usize;
    if s0 == DEAD as usize || ids[s0] != start || op.accept[DEAD as usize].is_some() {
        return false;
    }
    let mut d: usize = 1;
    while d < states
        invariant
            1 <= d <= states,
            states == op.accept@.len(),
            ids@.len() == states,
            op.wf(),
            forall|e: int| 0 < e < d ==> #[trigger] state_ok(op, nodes@, ids@, e),
        decreases states - d,
    {
        let list = match closure(nodes, ids[d]) {
            Some(l) => l,
            None => return false,
        };
        if !state_check(op, nodes, ids, d, &list) {
            return false;
        }
        assert(state_ok(op, nodes@, ids@, d as int));
        d += 1;
    }
    true
}

// ---- AP1's consequence: a possessive repeat answers as the greedy loop ----

/// Unit `c` is in the set NFA state `x` consumes: the repeated item's.
pub(crate) open spec fn loop_set(nodes: Seq<Node>, x: int, c: u8) -> bool {
    covers(nodes, x, c) is Some
}

/// Whether an item of a repeat's follow closure can take part in a match
/// with unit `c` right after the repeat (AP1's `conflicts` for the next
/// item, over the NFA): an item that consumes `c`; a match whose looks
/// would hold if the repeat gave back a `c`, which for multiline `$` is
/// the newline, for `\z` (or none) no unit, and for any other look every
/// unit.
pub(crate) open spec fn follow_conflicts(nodes: Seq<Node>, it: Item, c: u8, newline: u8) -> bool {
    match it {
        Item::Consume(id, _, _) => covers(nodes, id, c) is Some,
        Item::Accept(_, looks) => if looks == 0 || looks & LOOK_END != 0 {
            false
        } else if looks == LOOK_END_LINE {
            c == newline
        } else {
            true
        },
    }
}

/// AP1's criterion (`possess::disjoint(base, next)`: no character both
/// in what the repeat matches and in what may follow), over the NFA: no
/// unit is both in the repeated item's set (`x`'s) and a conflict of an
/// item of the follow closure `follow`.
pub(crate) open spec fn ap1_disjoint(nodes: Seq<Node>, x: int, follow: Seq<Item>, newline: u8) -> bool {
    forall|c: u8, j: int|
        0 <= j < follow.len() ==> !(#[trigger] loop_set(nodes, x, c) && #[trigger] follow_conflicts(
            nodes,
            follow[j],
            c,
            newline,
        ))
}

/// NFA state `u` is a greedy loop over state `x`, exiting to `e`:
/// `u` tries `x` first, then `e`, and `x` consumes a unit back to `u`.
pub(crate) open spec fn greedy_loop(nodes: Seq<Node>, u: int, x: int, e: int) -> bool {
    &&& 0 <= u < nodes.len()
    &&& u <= usize::MAX as int
    &&& 0 <= x < nodes.len()
    &&& 0 <= e
    &&& x != u
    &&& match nodes[u] {
        Node::Union(alts) => alts@.len() == 2 && alts@[0] as int == x && alts@[1] as int == e,
        _ => false,
    }
    &&& nodes[x] is Ranges
    &&& forall|b: u8| #[trigger] covers(nodes, x, b) is Some ==> covers(nodes, x, b) == Some(u as usize)
}

/// Where the possessive repeat stops from `p`: the first position at or
/// after it whose unit `x` does not consume.
pub(crate) open spec fn run_end(nodes: Seq<Node>, subject: Seq<u8>, x: int, p: int) -> int
    decreases subject.len() - p,
{
    if p < 0 || p >= subject.len() || !loop_set(nodes, x, subject[p]) {
        p
    } else {
        run_end(nodes, subject, x, p + 1)
    }
}

/// A closure that is found with some fuel is found the same with more.
proof fn lemma_items_fuel(nodes: Seq<Node>, id: int, slots: u32, looks: u8, fuel: nat)
    requires
        items(nodes, id, slots, looks, fuel) is Some,
    ensures
        items(nodes, id, slots, looks, fuel + 1) == items(nodes, id, slots, looks, fuel),
    decreases fuel, 1nat, 0nat,
{
    match nodes[id] {
        Node::Look(repr, next) => {
            if let Some(bit) = look_bit_spec(repr) {
                lemma_items_fuel(nodes, next as int, slots, looks | bit, (fuel - 1) as nat);
            }
        },
        Node::Capture(slot, next) => {
            if let Some(s) = capture_slots(slots, slot) {
                lemma_items_fuel(nodes, next as int, s, looks, (fuel - 1) as nat);
            }
        },
        Node::Union(alts) => {
            lemma_alts_fuel(nodes, alts@, 0, slots, looks, fuel);
        },
        _ => {},
    }
}

proof fn lemma_alts_fuel(nodes: Seq<Node>, alts: Seq<usize>, j: int, slots: u32, looks: u8, fuel: nat)
    requires
        items_alts(nodes, alts, j, slots, looks, fuel) is Some,
    ensures
        items_alts(nodes, alts, j, slots, looks, fuel + 1) == items_alts(nodes, alts, j, slots, looks, fuel),
    decreases fuel, 0nat, alts.len() - j,
{
    if 0 <= j < alts.len() {
        lemma_items_fuel(nodes, alts[j] as int, slots, looks, (fuel - 1) as nat);
        lemma_alts_fuel(nodes, alts, j + 1, slots, looks, fuel);
    }
}

/// `first` over a list with one item before it, from past that item.
proof fn lemma_first_shift(
    nodes: Seq<Node>,
    subject: Seq<u8>,
    newline: u8,
    head: Item,
    list: Seq<Item>,
    i: int,
    at: int,
    path: Seq<usize>,
    fuel: nat,
)
    requires
        0 <= i <= list.len(),
    ensures
        first(nodes, subject, newline, seq![head] + list, i + 1, at, path, fuel) == first(
            nodes,
            subject,
            newline,
            list,
            i,
            at,
            path,
            fuel,
        ),
    decreases list.len() - i,
{
    let l2 = seq![head] + list;
    if i < list.len() {
        assert(l2[i + 1] == list[i]);
        lemma_first_shift(nodes, subject, newline, head, list, i + 1, at, path, fuel);
    }
}

/// A list with a match that needs no look leads to a match.
proof fn lemma_plain_accept(
    nodes: Seq<Node>,
    subject: Seq<u8>,
    newline: u8,
    list: Seq<Item>,
    i: int,
    j: int,
    at: int,
    path: Seq<usize>,
    fuel: nat,
)
    requires
        0 <= i <= j < list.len(),
        0 <= at <= subject.len(),
        list[j] matches Item::Accept(_, looks) && looks == 0,
    ensures
        first(nodes, subject, newline, list, i, at, path, fuel) is Some,
    decreases j - i,
{
    super::onepass::lemma_no_looks(subject, at, newline);
    if i < j {
        lemma_plain_accept(nodes, subject, newline, list, i + 1, j, at, path, fuel);
    }
}

/// Where no item of `list[i..]` consumes `subject[at]` and no match's
/// looks hold there, nothing matches.
proof fn lemma_all_fail(
    nodes: Seq<Node>,
    subject: Seq<u8>,
    newline: u8,
    list: Seq<Item>,
    i: int,
    at: int,
    path: Seq<usize>,
    fuel: nat,
)
    requires
        0 <= i <= list.len(),
        0 <= at < subject.len(),
        forall|j: int|
            i <= j < list.len() ==> match #[trigger] list[j] {
                Item::Consume(id, _, _) => covers(nodes, id, subject[at]) is None,
                Item::Accept(_, looks) => !super::onepass::looks_spec(looks, subject, at, newline),
            },
    ensures
        first(nodes, subject, newline, list, i, at, path, fuel) is None,
    decreases list.len() - i,
{
    if i < list.len() {
        let _ = list[i];
        lemma_all_fail(nodes, subject, newline, list, i + 1, at, path, fuel);
    }
}

/// Under AP1's criterion, the follow closure matches nowhere inside the
/// repeat's run where it does not match at the run's end: at a unit the
/// repeat consumes, the follow can consume nothing and its match's looks
/// fail, unless it has a match with no looks, which matches at the end
/// too.
proof fn lemma_follow_inside(
    nodes: Seq<Node>,
    subject: Seq<u8>,
    newline: u8,
    x: int,
    follow: Seq<Item>,
    k: int,
    q: int,
    path: Seq<usize>,
    path_q: Seq<usize>,
    fuel: nat,
)
    requires
        ap1_disjoint(nodes, x, follow, newline),
        0 <= k < q <= subject.len(),
        loop_set(nodes, x, subject[k]),
        first(nodes, subject, newline, follow, 0, q, path_q, fuel) is None,
    ensures
        first(nodes, subject, newline, follow, 0, k, path, fuel) is None,
{
    let c = subject[k];
    assert forall|j: int| 0 <= j < follow.len() implies match #[trigger] follow[j] {
        Item::Consume(id, _, _) => covers(nodes, id, subject[k]) is None,
        Item::Accept(_, looks) => !super::onepass::looks_spec(looks, subject, k, newline),
    } by {
        assert(!(loop_set(nodes, x, c) && follow_conflicts(nodes, follow[j], c, newline)));
        if let Item::Accept(_, looks) = follow[j] {
            if looks == 0 {
                lemma_plain_accept(nodes, subject, newline, follow, 0, j, q, path_q, fuel);
            } else if looks & LOOK_END != 0 {
            } else {
                assert(looks == LOOK_END_LINE);
                assert(LOOK_END_LINE & LOOK_END_LINE != 0) by (bit_vector);
            }
        }
    }
    lemma_all_fail(nodes, subject, newline, follow, 0, k, path, fuel);
}

/// A greedy loop whose follow meets AP1's criterion answers as the
/// possessive repeat: the longest run of the loop's units, then the
/// follow, with nothing given back.
pub(crate) proof fn lemma_possessive_is_greedy(
    nodes: Seq<Node>,
    subject: Seq<u8>,
    newline: u8,
    u: int,
    x: int,
    e: int,
    p: int,
    path: Seq<usize>,
    fuel: nat,
)
    requires
        greedy_loop(nodes, u, x, e),
        items(nodes, u, 0, 0, fuel) is Some,
        items(nodes, e, 0, 0, fuel) matches Some(follow) && ap1_disjoint(nodes, x, follow, newline),
        0 <= p <= subject.len(),
        path.len() <= WIDE,
    ensures
        walk(nodes, subject, newline, u, p, path, fuel) == walk(
            nodes,
            subject,
            newline,
            e,
            run_end(nodes, subject, x, p),
            path,
            fuel,
        ),
    decreases subject.len() - p,
{
    let follow = items(nodes, e, 0, 0, fuel).unwrap();
    // The loop's closure: `x`, then the follow's.
    let alts = match nodes[u] {
        Node::Union(a) => a@,
        _ => seq![],
    };
    assert(alts.len() == 2 && alts[0] as int == x && alts[1] as int == e);
    assert(fuel > 0);
    let f1 = (fuel - 1) as nat;
    assert(items(nodes, u, 0, 0, fuel) == items_alts(nodes, alts, 0, 0, 0, fuel));
    let a0 = items(nodes, x, 0, 0, f1);
    let a1 = items_alts(nodes, alts, 1, 0, 0, fuel);
    let ex = items(nodes, e, 0, 0, f1);
    let a2 = items_alts(nodes, alts, 2, 0, 0, fuel);
    assert(a2 == Some(Seq::<Item>::empty()));
    assert(items_alts(nodes, alts, 0, 0, 0, fuel) == match a0 {
        Some(a) => match a1 {
            Some(b) => Some(a + b),
            None => None,
        },
        None => None,
    });
    assert(a1 == match ex {
        Some(a) => match a2 {
            Some(b) => Some(a + b),
            None => None,
        },
        None => None,
    });
    assert(a0 is Some && a1 is Some);
    assert(ex is Some);
    assert(a0 == Some(seq![Item::Consume(x, 0, 0)]));
    lemma_items_fuel(nodes, e, 0, 0, f1);
    assert(ex == Some(follow));
    let list = seq![Item::Consume(x, 0, 0)] + follow;
    assert(items(nodes, u, 0, 0, fuel) == Some(list)) by {
        assert(follow + Seq::<Item>::empty() =~= follow);
    }
    super::onepass::lemma_no_looks(subject, p, newline);
    lemma_save_none(path, p as usize);
    lemma_first_shift(nodes, subject, newline, Item::Consume(x, 0, 0), follow, 0, p, path, fuel);
    let q = run_end(nodes, subject, x, p);
    lemma_run_end(nodes, subject, x, p);
    assert(walk(nodes, subject, newline, u, p, path, fuel) == first(nodes, subject, newline, list, 0, p, path, fuel));
    assert(walk(nodes, subject, newline, e, p, path, fuel) == first(nodes, subject, newline, follow, 0, p, path, fuel));
    assert(walk(nodes, subject, newline, e, q, path, fuel) == first(nodes, subject, newline, follow, 0, q, path, fuel));
    assert(list[0] == Item::Consume(x, 0, 0));
    if p < subject.len() && loop_set(nodes, x, subject[p]) {
        assert(covers(nodes, x, subject[p]) == Some(u as usize));
        lemma_possessive_is_greedy(nodes, subject, newline, u, x, e, p + 1, path, fuel);
        assert(run_end(nodes, subject, x, p + 1) == q);
        lemma_run_end(nodes, subject, x, p + 1);
        assert(super::onepass::save_spec(path, 0, p as usize) == path);
        let inner = walk(nodes, subject, newline, u as int, p + 1, path, fuel);
        assert(inner == walk(nodes, subject, newline, e, q, path, fuel));
        assert(first(nodes, subject, newline, list, 0, p, path, fuel) == match inner {
            Some(r) => Some(r),
            None => first(nodes, subject, newline, list, 1, p, path, fuel),
        });
        if inner is None {
            lemma_follow_inside(nodes, subject, newline, x, follow, p, q, path, path, fuel);
        }
    } else {
        assert(q == p);
        assert(first(nodes, subject, newline, list, 0, p, path, fuel) == first(nodes, subject, newline, list, 1, p, path, fuel));
    }
}

/// `run_end` is at or after where it starts, and in the subject.
proof fn lemma_run_end(nodes: Seq<Node>, subject: Seq<u8>, x: int, p: int)
    requires
        0 <= p <= subject.len(),
    ensures
        p <= run_end(nodes, subject, x, p) <= subject.len(),
    decreases subject.len() - p,
{
    if p < subject.len() && loop_set(nodes, x, subject[p]) {
        lemma_run_end(nodes, subject, x, p + 1);
    }
}

/// [`follow_conflicts`], computed.
fn conflicts_of(nodes: &[Node], it: XItem, c: u8, newline: u8) -> (r: bool)
    ensures
        r == follow_conflicts(nodes@, xview(it), c, newline),
{
    match it {
        XItem::Consume(id, _, _) => covers_of(nodes, id, c).is_some(),
        XItem::Accept(_, looks) => if looks == 0 || looks & LOOK_END != 0 {
            false
        } else if looks == LOOK_END_LINE {
            c == newline
        } else {
            true
        },
    }
}

/// AP1's bridge, checked: `u` is a greedy loop over `x` exiting to `e`
/// whose follow closure meets AP1's criterion, so the loop answers as
/// the possessive repeat (`lemma_possessive_is_greedy`).
pub(crate) fn possessive_ok(nodes: &[Node], u: usize, x: usize, e: usize, newline: u8) -> (r: bool)
    ensures
        r ==> greedy_loop(nodes@, u as int, x as int, e as int),
        r ==> items(nodes@, u as int, 0, 0, nodes@.len()) is Some,
        r ==> (items(nodes@, e as int, 0, 0, nodes@.len()) matches Some(f) && ap1_disjoint(nodes@, x as int, f, newline)),
{
    if u >= nodes.len() || x >= nodes.len() || x == u {
        return false;
    }
    match &nodes[u] {
        Node::Union(alts) => if alts.len() != 2 || alts[0] != x || alts[1] != e {
            return false;
        },
        _ => return false,
    }
    if let Node::Ranges(_) = &nodes[x] {
    } else {
        return false;
    }
    let mut b: u32 = 0;
    while b < 256
        invariant
            b <= 256,
            forall|c: u8| (c as u32) < b ==> (#[trigger] covers(nodes@, x as int, c) is Some ==> covers(nodes@, x as int, c) == Some(u)),
        decreases 256 - b,
    {
        let c = b as u8;
        if let Some(t) = covers_of(nodes, x, c) {
            if t != u {
                return false;
            }
        }
        b += 1;
    }
    proof {
        assert forall|c: u8| #[trigger] covers(nodes@, x as int, c) is Some implies covers(nodes@, x as int, c) == Some(u) by {
            assert((c as u32) < b);
        }
    }
    if closure(nodes, u).is_none() {
        return false;
    }
    let follow = match closure(nodes, e) {
        Some(f) => f,
        None => return false,
    };
    disjoint_ok(nodes, x, &follow, newline)
}

/// [`ap1_disjoint`], checked: no unit `x` consumes is a conflict of an
/// item of `follow`.
fn disjoint_ok(nodes: &[Node], x: usize, follow: &[XItem], newline: u8) -> (r: bool)
    ensures
        r ==> ap1_disjoint(nodes@, x as int, xviews(follow@), newline),
{
    let ghost fl = xviews(follow@);
    let mut b: u32 = 0;
    while b < 256
        invariant
            b <= 256,
            fl == xviews(follow@),
            forall|c: u8, j: int|
                (c as u32) < b && 0 <= j < fl.len() ==> !(#[trigger] loop_set(nodes@, x as int, c) && #[trigger] follow_conflicts(
                    nodes@,
                    fl[j],
                    c,
                    newline,
                )),
        decreases 256 - b,
    {
        let c = b as u8;
        if covers_of(nodes, x, c).is_some() {
            let mut j: usize = 0;
            while j < follow.len()
                invariant
                    j <= follow@.len(),
                    fl == xviews(follow@),
                    loop_set(nodes@, x as int, c),
                    forall|m: int| 0 <= m < j ==> !#[trigger] follow_conflicts(nodes@, fl[m], c, newline),
                decreases follow@.len() - j,
            {
                if conflicts_of(nodes, follow[j], c, newline) {
                    return false;
                }
                j += 1;
            }
        }
        b += 1;
    }
    proof {
        assert forall|c: u8, j: int| 0 <= j < fl.len() implies !(#[trigger] loop_set(nodes@, x as int, c) && #[trigger] follow_conflicts(
            nodes@,
            fl[j],
            c,
            newline,
        )) by {
            assert((c as u32) < b);
        }
    }
    true
}

/// NFA state `o` is a greedy optional unit: `o` tries `x` first, then
/// `e`, and `x` consumes a unit to `e`.
pub(crate) open spec fn greedy_optional(nodes: Seq<Node>, o: int, x: int, e: int) -> bool {
    &&& 0 <= o < nodes.len()
    &&& 0 <= x < nodes.len()
    &&& 0 <= e <= usize::MAX as int
    &&& match nodes[o] {
        Node::Union(alts) => alts@.len() == 2 && alts@[0] as int == x && alts@[1] as int == e,
        _ => false,
    }
    &&& nodes[x] is Ranges
    &&& forall|b: u8| #[trigger] covers(nodes, x, b) is Some ==> covers(nodes, x, b) == Some(e as usize)
}

/// A greedy optional unit whose follow meets AP1's criterion answers as
/// the possessive one: the unit if `x` consumes it, then the follow, with
/// nothing given back.
pub(crate) proof fn lemma_possessive_optional(
    nodes: Seq<Node>,
    subject: Seq<u8>,
    newline: u8,
    o: int,
    x: int,
    e: int,
    p: int,
    path: Seq<usize>,
    fuel: nat,
)
    requires
        greedy_optional(nodes, o, x, e),
        items(nodes, o, 0, 0, fuel) is Some,
        items(nodes, e, 0, 0, fuel) matches Some(follow) && ap1_disjoint(nodes, x, follow, newline),
        0 <= p <= subject.len(),
        path.len() <= WIDE,
    ensures
        walk(nodes, subject, newline, o, p, path, fuel) == walk(
            nodes,
            subject,
            newline,
            e,
            if p < subject.len() && loop_set(nodes, x, subject[p]) {
                p + 1
            } else {
                p
            },
            path,
            fuel,
        ),
{
    let follow = items(nodes, e, 0, 0, fuel).unwrap();
    let alts = match nodes[o] {
        Node::Union(a) => a@,
        _ => seq![],
    };
    assert(alts.len() == 2 && alts[0] as int == x && alts[1] as int == e);
    assert(fuel > 0);
    let f1 = (fuel - 1) as nat;
    assert(items(nodes, o, 0, 0, fuel) == items_alts(nodes, alts, 0, 0, 0, fuel));
    let a0 = items(nodes, x, 0, 0, f1);
    let a1 = items_alts(nodes, alts, 1, 0, 0, fuel);
    let ex = items(nodes, e, 0, 0, f1);
    let a2 = items_alts(nodes, alts, 2, 0, 0, fuel);
    assert(a2 == Some(Seq::<Item>::empty()));
    assert(items_alts(nodes, alts, 0, 0, 0, fuel) == match a0 {
        Some(a) => match a1 {
            Some(b) => Some(a + b),
            None => None,
        },
        None => None,
    });
    assert(a1 == match ex {
        Some(a) => match a2 {
            Some(b) => Some(a + b),
            None => None,
        },
        None => None,
    });
    assert(a0 is Some && a1 is Some);
    assert(ex is Some);
    assert(a0 == Some(seq![Item::Consume(x, 0, 0)]));
    lemma_items_fuel(nodes, e, 0, 0, f1);
    let list = seq![Item::Consume(x, 0, 0)] + follow;
    assert(items(nodes, o, 0, 0, fuel) == Some(list)) by {
        assert(follow + Seq::<Item>::empty() =~= follow);
    }
    super::onepass::lemma_no_looks(subject, p, newline);
    lemma_save_none(path, p as usize);
    lemma_first_shift(nodes, subject, newline, Item::Consume(x, 0, 0), follow, 0, p, path, fuel);
    assert(walk(nodes, subject, newline, o, p, path, fuel) == first(nodes, subject, newline, list, 0, p, path, fuel));
    assert(walk(nodes, subject, newline, e, p, path, fuel) == first(nodes, subject, newline, follow, 0, p, path, fuel));
    assert(list[0] == Item::Consume(x, 0, 0));
    if p < subject.len() && loop_set(nodes, x, subject[p]) {
        assert(covers(nodes, x, subject[p]) == Some(e as usize));
        assert(super::onepass::save_spec(path, 0, p as usize) == path);
        let inner = walk(nodes, subject, newline, e, p + 1, path, fuel);
        assert(first(nodes, subject, newline, list, 0, p, path, fuel) == match inner {
            Some(r) => Some(r),
            None => first(nodes, subject, newline, list, 1, p, path, fuel),
        });
        if inner is None {
            assert(inner == first(nodes, subject, newline, follow, 0, p + 1, path, fuel));
            lemma_follow_inside(nodes, subject, newline, x, follow, p, p + 1, path, path, fuel);
        }
    } else {
        assert(first(nodes, subject, newline, list, 0, p, path, fuel) == first(nodes, subject, newline, list, 1, p, path, fuel));
    }
}

/// AP1's bridge for an optional unit, checked: `o` is a greedy optional
/// unit over `x` exiting to `e` whose follow closure meets AP1's
/// criterion (`lemma_possessive_optional`).
pub(crate) fn optional_ok(nodes: &[Node], o: usize, x: usize, e: usize, newline: u8) -> (r: bool)
    ensures
        r ==> greedy_optional(nodes@, o as int, x as int, e as int),
        r ==> items(nodes@, o as int, 0, 0, nodes@.len()) is Some,
        r ==> (items(nodes@, e as int, 0, 0, nodes@.len()) matches Some(f) && ap1_disjoint(nodes@, x as int, f, newline)),
{
    if o >= nodes.len() || x >= nodes.len() {
        return false;
    }
    match &nodes[o] {
        Node::Union(alts) => if alts.len() != 2 || alts[0] != x || alts[1] != e {
            return false;
        },
        _ => return false,
    }
    if let Node::Ranges(_) = &nodes[x] {
    } else {
        return false;
    }
    let mut b: u32 = 0;
    while b < 256
        invariant
            b <= 256,
            forall|c: u8| (c as u32) < b ==> (#[trigger] covers(nodes@, x as int, c) is Some ==> covers(nodes@, x as int, c) == Some(e)),
        decreases 256 - b,
    {
        let c = b as u8;
        if let Some(t) = covers_of(nodes, x, c) {
            if t != e {
                return false;
            }
        }
        b += 1;
    }
    proof {
        assert forall|c: u8| #[trigger] covers(nodes@, x as int, c) is Some implies covers(nodes@, x as int, c) == Some(e) by {
            assert((c as u32) < b);
        }
    }
    if closure(nodes, o).is_none() {
        return false;
    }
    let follow = match closure(nodes, e) {
        Some(f) => f,
        None => return false,
    };
    disjoint_ok(nodes, x, &follow, newline)
}

} // verus!
