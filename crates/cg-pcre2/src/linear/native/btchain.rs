//! A chain map for a program with recursion (BT-recurse, #1515): the
//! premise `spec::rec_ready` asks of a program before `spec::specified_cv`
//! admits its calls and called groups' ends (`levels::chained`, the
//! compiler's nesting of called groups), built and checked so that
//! `vm::bt::bt_scan` can admit those programs to native code.
//!
//! [`chain_build`] follows the moves from instruction 0, then from each
//! instruction no move reached, as `vm::ref_model`'s census mirror does,
//! and [`chain_check`] decides `levels::chain_ok` of what it built. The
//! build carries no proof: the check is what the admission rests on. The
//! first slice checked programs with no verb, no atomic group and no
//! lookaround only, whose chains hold called groups' nodes only; since
//! BT-recurse-cut (#1643) the chains hold openers too (an `AtomicStart`, a
//! `LookStart` the state model runs as a group), and the check takes
//! every arm of `levels::chain_moves`.

// Casts between `usize` and `i64` of instruction indices (an opener in a
// chain), below 0x1000, as `btscope`'s.
#![allow(clippy::cast_possible_wrap, clippy::cast_sign_loss)]

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::vm::levels::{
    acc_ret_ok, after_node, call_in, chain_moves, chain_ok, chained, gnode, grow, lemma_after_node,
    lemma_opens_push, opens, to,
};
use crate::vm::prog::{Condition, Inst, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::end_from;

verus! {

/// A chain's view.
pub(crate) open spec fn cv(c: Vec<i64>) -> Seq<int> {
    c@.map_values(|x: i64| x as int)
}

/// A chain map's view.
pub(crate) open spec fn chv(ch: Seq<Vec<i64>>) -> Seq<Seq<int>> {
    Seq::new(ch.len(), |k: int| cv(ch[k]))
}

/// Group `g`'s node ([`gnode`]).
fn gnode_x(g: u32) -> (r: i64)
    ensures
        r as int == gnode(g as int),
{
    -(g as i64) - 2
}

/// The first `GroupEnd { group }` at or after `from` (`spec::end_from`),
/// `None` for none (VS-accept-c).
fn end_from_x<U>(p: &Program<U>, from: usize, group: u32) -> (r: Option<usize>)
    ensures
        r matches Some(e) ==> e as int == end_from(*p, from as int, group) && e < p.insts@.len(),
        r is None ==> end_from(*p, from as int, group) == -1,
{
    let n = p.insts.len();
    let mut k = from;
    while k < n
        invariant
            n == p.insts@.len(),
            from <= k,
            end_from(*p, from as int, group) == end_from(*p, k as int, group),
        decreases n - k,
    {
        if let Inst::GroupEnd { group: g } = p.insts[k] {
            if g == group {
                return Some(k);
            }
        }
        k += 1;
    }
    None
}

/// `spec::accept_ret` of the instruction at `k`, computed
/// (BT-accept-rec, #1771): where an `(*ACCEPT)` inside the call at `k`
/// returns through, `None` for -1.
pub(crate) fn accept_ret_x<U>(p: &Program<U>, k: usize) -> (r: Option<usize>)
    requires
        k < p.insts@.len(),
    ensures
        r matches Some(e) ==> e as int == crate::vm::spec::accept_ret(*p, k as int) && e < p.insts@.len(),
        r is None ==> crate::vm::spec::accept_ret(*p, k as int) == -1,
{
    match p.insts[k] {
        Inst::Recurse { group, target, .. } => match end_from_x(p, target as usize, group) {
            Some(e) => Some(e),
            None => end_from_x(p, 0, group),
        },
        _ => None,
    }
}

/// `levels::acc_ret_ok` of the call at `k` into `group` whose target is
/// `target`, checked (VS-accept-c): the `GroupEnd` an `(*ACCEPT)` inside
/// it returns through (`spec::accept_ret`) has the group's node last in
/// its chain, where there is one.
fn acc_ret_x<U>(p: &Program<U>, ch: &Vec<Vec<i64>>, Ghost(k): Ghost<int>, group: u32, target: usize) -> (r: bool)
    requires
        ch@.len() == p.insts@.len(),
        0 <= k < p.insts@.len(),
        target < p.insts@.len(),
        p.insts@[k] matches Inst::Recurse { group: g, target: t, .. } && g == group && t as int == target,
    ensures
        r ==> acc_ret_ok(*p, chv(ch@), k, group),
{
    let e = match end_from_x(p, target, group) {
        Some(e) => Some(e),
        None => end_from_x(p, 0, group),
    };
    match e {
        Some(e) => {
            let d = &ch[e];
            assert(chv(ch@)[e as int] == cv(*d));
            d.len() > 0 && d[d.len() - 1] == gnode_x(group)
        },
        None => true,
    }
}

/// `levels::call_in` of `c` and group `group`, checked (BT-rec-shared,
/// #1843): from the chain's end back, only nodes of other groups come
/// before the group's last node.
pub(crate) fn call_in_x(c: &Vec<i64>, group: u32) -> (r: bool)
    ensures
        r ==> call_in(cv(*c), group as int),
{
    let g = gnode_x(group);
    let ghost cs = cv(*c);
    let mut i = c.len();
    assert(cs.subrange(0, i as int) =~= cs);
    while i > 0
        invariant
            i <= c@.len(),
            cs == cv(*c),
            g as int == gnode(group as int),
            call_in(cs.subrange(0, i as int), group as int) ==> call_in(cs, group as int),
        decreases i,
    {
        let x = c[i - 1];
        let ghost b = cs.subrange(0, i - 1);
        proof {
            assert(cs.subrange(0, i as int) =~= b.push(x as int));
            lemma_after_node(b, group as int, x as int);
        }
        if x == g {
            proof {
                assert(opens(Seq::<int>::empty()) =~= Seq::<int>::empty());
            }
            return true;
        }
        if x >= 0 {
            return false;
        }
        proof {
            if call_in(b, group as int) {
                let t = after_node(b, group as int)->Some_0;
                lemma_opens_push(t, x as int);
            }
        }
        i -= 1;
    }
    false
}

/// Whether `c` holds `x`.
fn has_x(c: &Vec<i64>, x: i64) -> (r: bool)
    ensures
        r == cv(*c).contains(x as int),
{
    let mut i = 0;
    while i < c.len()
        invariant
            i <= c@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] c@[j] != x,
        decreases c@.len() - i,
    {
        if c[i] == x {
            assert(cv(*c)[i as int] == x as int);
            return true;
        }
        i += 1;
    }
    assert(!cv(*c).contains(x as int)) by {
        if cv(*c).contains(x as int) {
            let j = choose|j: int| 0 <= j < cv(*c).len() && cv(*c)[j] == x as int;
            assert(c@[j] == x);
        }
    }
    false
}

/// Whether the first `len` entries of `a` and `b` agree.
fn pre_x(a: &Vec<i64>, b: &Vec<i64>, len: usize) -> (r: bool)
    requires
        len <= a@.len(),
        len <= b@.len(),
    ensures
        r == (cv(*a).subrange(0, len as int) == cv(*b).subrange(0, len as int)),
{
    let mut i = 0;
    while i < len
        invariant
            i <= len,
            len <= a@.len(),
            len <= b@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] a@[j] == b@[j],
        decreases len - i,
    {
        if a[i] != b[i] {
            assert(cv(*a).subrange(0, len as int)[i as int] != cv(*b).subrange(0, len as int)[i as int]);
            return false;
        }
        i += 1;
    }
    assert(cv(*a).subrange(0, len as int) =~= cv(*b).subrange(0, len as int));
    true
}

/// [`grow`] of `c` (its first `len` entries) to `d`.
fn grow_x(c: &Vec<i64>, len: usize, d: &Vec<i64>) -> (r: bool)
    requires
        len <= c@.len(),
    ensures
        r == grow(cv(*c).subrange(0, len as int), cv(*d)),
{
    let ghost cs = cv(*c).subrange(0, len as int);
    let ghost dv = cv(*d);
    if d.len() == len {
        let r = pre_x(c, d, len);
        assert(dv.subrange(0, len as int) =~= dv);
        return r;
    }
    if d.len() == 0 || d.len() - 1 != len {
        assert(dv.len() != cs.len());
        return false;
    }
    assert(dv.drop_last() =~= dv.subrange(0, len as int));
    assert(dv.len() != cs.len());
    if !pre_x(c, d, len) {
        return false;
    }
    let x = d[len];
    assert(dv.last() == x as int);
    if x > -2 {
        return false;
    }
    let mut i = 0;
    while i < len
        invariant
            i <= len,
            len <= c@.len(),
            cs == cv(*c).subrange(0, len as int),
            dv == cv(*d),
            dv.len() == len + 1,
            dv.last() == x as int,
            dv.drop_last() == cs,
            x <= -2,
            forall|j: int| 0 <= j < i ==> #[trigger] c@[j] != x,
        decreases len - i,
    {
        if c[i] == x {
            assert(cs[i as int] == x as int);
            assert(cs.contains(x as int));
            return false;
        }
        i += 1;
    }
    assert(!cs.contains(x as int)) by {
        if cs.contains(x as int) {
            let j = choose|j: int| 0 <= j < cs.len() && cs[j] == x as int;
            assert(c@[j] == x);
        }
    }
    true
}

/// [`to`] from `c` (its first `len` entries) to instruction `t`.
fn to_x<U>(p: &Program<U>, ch: &Vec<Vec<i64>>, c: &Vec<i64>, len: usize, t: usize) -> (r: bool)
    requires
        len <= c@.len(),
        ch@.len() == p.insts@.len(),
    ensures
        r == to(*p, chv(ch@), cv(*c).subrange(0, len as int), t as int),
{
    if t >= p.insts.len() {
        return false;
    }
    let r = grow_x(c, len, &ch[t]);
    assert(chv(ch@)[t as int] == cv(ch@[t as int]));
    r
}

/// A chain of node entries only has no opener.
proof fn lemma_opens_none(c: Seq<int>)
    requires
        forall|i: int| 0 <= i < c.len() ==> #[trigger] c[i] < 0,
    ensures
        opens(c).len() == 0,
    decreases c.len(),
{
    if c.len() > 0 {
        let d = c.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies #[trigger] d[i] < 0 by {
            assert(d[i] == c[i]);
        }
        lemma_opens_none(d);
        assert(c.last() == c[c.len() - 1]);
    }
}

/// `levels::chain_moves` of the instruction at `k`, checked: an opener's
/// body entered with it pushed, an `AtomicEnd` going on in its
/// `AtomicStart`'s chain, a group lookaround's `LookEnd` in its body's
/// chain and the move past it in the `LookStart`'s, a one-step
/// lookaround's skip (BT-recurse-cut).
fn moves_x<U>(p: &Program<U>, ch: &Vec<Vec<i64>>, k: usize) -> (r: bool)
    requires
        ch@.len() == p.insts@.len(),
        k < p.insts@.len(),
    ensures
        r ==> chain_moves(*p, chv(ch@), k as int),
{
    reveal(chain_moves);
    let n = p.insts.len();
    let c = &ch[k];
    let len = c.len();
    let ghost cs = cv(*c);
    assert(chv(ch@)[k as int] == cs);
    assert(cs.subrange(0, len as int) =~= cs);
    match p.insts[k] {
        Inst::Jump(t) => to_x(p, ch, c, len, t as usize),
        Inst::Split { first, second } => to_x(p, ch, c, len, first as usize) && to_x(p, ch, c, len, second as usize),
        Inst::Cond { no, .. } => k + 1 < n && to_x(p, ch, c, len, k + 1) && to_x(p, ch, c, len, no as usize),
        Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => k + 1 < n && to_x(p, ch, c, len, k + 1) && to_x(
            p,
            ch,
            c,
            len,
            exit as usize,
        ),
        Inst::Fail | Inst::Match => true,
        Inst::RepeatOne { .. } => n >= 2 && k < n - 2 && to_x(p, ch, c, len, k + 2),
        Inst::Recurse { group, target, .. } => {
            if !(k + 1 < n && to_x(p, ch, c, len, k + 1)) || target as usize >= n {
                return false;
            }
            let d = &ch[target as usize];
            assert(chv(ch@)[target as int] == cv(*d));
            call_in_x(d, group) && acc_ret_x(p, ch, Ghost(k as int), group, target as usize)
        },
        Inst::GroupEnd { group } => {
            if k + 1 >= n {
                return false;
            }
            let g = gnode_x(group);
            if has_x(c, g) {
                if len == 0 || c[len - 1] != g {
                    return false;
                }
                proof {
                    assert(cs.drop_last() =~= cs.subrange(0, len - 1));
                    assert(cs.last() == g as int);
                }
                to_x(p, ch, c, len - 1, k + 1)
            } else {
                to_x(p, ch, c, len, k + 1)
            }
        },
        Inst::LookEnd => true,
        // An opener (BT-recurse-cut): its body starts with it pushed.
        Inst::AtomicStart => {
            if k > 0x1000 {
                return false;
            }
            let d = push_x(c, k);
            assert(cv(d).subrange(0, d@.len() as int) =~= cv(d));
            to_x(p, ch, &d, d.len(), k + 1)
        },
        Inst::AtomicEnd => {
            if len == 0 {
                return false;
            }
            let o = c[len - 1];
            assert(cs.last() == o as int);
            if o < 0 {
                return false;
            }
            if o > 0x1000 {
                return false;
            }
            let ou = o as usize;
            if ou >= n {
                return false;
            }
            if !matches!(p.insts[ou], Inst::AtomicStart) {
                return false;
            }
            let e = &ch[ou];
            assert(chv(ch@)[ou as int] == cv(*e));
            assert(cv(*e).subrange(0, e.len() as int) =~= cv(*e));
            k + 1 < n && to_x(p, ch, e, e.len(), k + 1)
        },
        Inst::LookStart { end, .. } => {
            if super::btenc::look_g_x(p, k) {
                let ee = end as usize;
                if k > 0x1000 || k + 1 >= n || ee >= n || ee + 1 >= n {
                    return false;
                }
                let d = push_x(c, k);
                assert(cv(d).subrange(0, d@.len() as int) =~= cv(d));
                let at_end = &ch[ee];
                assert(chv(ch@)[ee as int] == cv(*at_end));
                to_x(p, ch, &d, d.len(), k + 1) && eq_x(at_end, &d) && to_x(p, ch, c, len, ee + 1)
            } else if super::btenc::look1_x(p, k) {
                n >= 3 && k < n - 3 && to_x(p, ch, c, len, k + 3)
            } else {
                true
            }
        },
        Inst::Verb { .. } => {
            if super::btscope::verb_kind_x(p, k) != 0 {
                k + 1 < n && to_x(p, ch, c, len, k + 1)
            } else {
                true
            }
        },
        _ => k + 1 < n && to_x(p, ch, c, len, k + 1),
    }
}

/// `c` with the opener `k` pushed.
fn push_x(c: &Vec<i64>, k: usize) -> (r: Vec<i64>)
    requires
        k <= 0x1000,
    ensures
        cv(r) == cv(*c).push(k as int),
        r@.len() == c@.len() + 1,
{
    let mut r = copy_x(c);
    r.push(k as i64);
    assert(cv(r) =~= cv(*c).push(k as int));
    r
}

/// Whether `a` and `b` are the same chain.
fn eq_x(a: &Vec<i64>, b: &Vec<i64>) -> (r: bool)
    ensures
        r == (cv(*a) == cv(*b)),
{
    if a.len() != b.len() {
        assert(cv(*a).len() != cv(*b).len());
        return false;
    }
    let r = pre_x(a, b, a.len());
    assert(cv(*a).subrange(0, a.len() as int) =~= cv(*a));
    assert(cv(*b).subrange(0, b.len() as int) =~= cv(*b));
    r
}

/// `levels::chain_ok` of `ch`, checked (with [`moves_x`]).
pub(crate) fn chain_check<U>(p: &Program<U>, ch: &Vec<Vec<i64>>) -> (r: bool)
    ensures
        r ==> chain_ok(*p, chv(ch@)),
        r ==> chained(*p),
{
    let n = p.insts.len();
    if ch.len() != n {
        return false;
    }
    if n > 0 {
        let c0 = &ch[0];
        let mut i = 0;
        while i < c0.len()
            invariant
                i <= c0@.len(),
                forall|j: int| 0 <= j < i ==> #[trigger] c0@[j] < 0,
            decreases c0@.len() - i,
        {
            if c0[i] >= 0 {
                return false;
            }
            i += 1;
        }
        proof {
            assert(chv(ch@)[0] == cv(*c0));
            assert forall|j: int| 0 <= j < cv(*c0).len() implies #[trigger] cv(*c0)[j] < 0 by {
                assert(c0@[j] < 0);
            }
            lemma_opens_none(cv(*c0));
        }
    }
    let mut k = 0;
    while k < n
        invariant
            n == p.insts@.len() == ch@.len(),
            k <= n,
            forall|j: int| 0 <= j < k ==> #[trigger] chain_moves(*p, chv(ch@), j),
        decreases n - k,
    {
        if !moves_x(p, ch, k) {
            return false;
        }
        k += 1;
    }
    proof {
        assert(chain_ok(*p, chv(ch@)));
        assert(chained(*p));
    }
    true
}

/// Every call's return list is one of the program's (`spec::rec_ready`'s
/// second clause).
pub(crate) fn ret_lists_x<U>(p: &Program<U>) -> (r: bool)
    ensures
        r ==> forall|k: int|
            0 <= k < p.insts@.len() ==> (#[trigger] p.insts@[k] matches Inst::Recurse { returns: Some(l), .. } ==> (l as int)
                < p.lists@.len()),
{
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            forall|j: int|
                0 <= j < k ==> (#[trigger] p.insts@[j] matches Inst::Recurse { returns: Some(l), .. } ==> (l as int)
                    < p.lists@.len()),
        decreases p.insts@.len() - k,
    {
        if let Inst::Recurse { returns: Some(l), .. } = p.insts[k] {
            if l as usize >= p.lists.len() {
                return false;
            }
        }
        k += 1;
    }
    true
}

/// Which arm a recursion condition at `k` takes inside a call into group
/// `g` (BT-cond-R, #1794): `Some(true)` past the `Cond`, `Some(false)` at
/// its "no" branch, `None` where `k` is no recursion condition or its list
/// is not in the program. `(?(R)` holds inside any call, `(?(Rn)` when n
/// is `g`, `(?(R&name)` when `g` is in the list (`spec::cond_r_holds`).
fn cond_r_arm<U>(p: &Program<U>, k: usize, g: u32) -> (r: Option<bool>)
    requires
        k < p.insts@.len(),
{
    match p.insts[k] {
        Inst::Cond { cond: Condition::Recursion, .. } => Some(true),
        Inst::Cond { cond: Condition::RecursionGroup(n), .. } => Some(n == g),
        Inst::Cond { cond: Condition::RecursionList(l), .. } => {
            if (l as usize) >= p.lists.len() {
                return None;
            }
            let list = &p.lists[l as usize];
            let mut i = 0;
            while i < list.len()
                decreases list@.len() - i,
            {
                if list[i] == g {
                    return Some(true);
                }
                i += 1;
            }
            Some(false)
        },
        _ => None,
    }
}

/// The instructions control may go on to from `k` without consuming a
/// unit (an over-approximation): a unit test's item consumes one, a
/// `RepeatOne` of at least one consumes; everything else may not, a
/// call goes into its group, a called group's end may return after any
/// call into its group and an `(*ACCEPT)` after any call (`calls`: each
/// call's group and the instruction after it), so a call comes back
/// to the instruction after it only where the search reaches a return
/// from its group (BT-recurse-loop, R3). Pushed onto `work` unless
/// `seen`; `accepted` says an `(*ACCEPT)` already pushed every call's
/// after in this search.
///
/// The search runs in two phases (BT-cond-R, #1794), each instruction
/// `j` standing for itself in the first and for `n + j` in the second
/// (`seen` and `work` hold both). In the first, `pre` is the group whose
/// call the search began in, and no further call has been entered or
/// returned from, so that call is the innermost open one: a recursion
/// condition takes only the arm it answers inside that call
/// ([`cond_r_arm`]), its group's `GroupEnd` returns from it and so ends
/// the path, and another group's `GroupEnd` goes on inline only
/// (BT-recurse-loop, R2). A call's move into its group, a group end's
/// returns and an `(*ACCEPT)`'s go on in the second phase, where every
/// condition takes both arms and every group end may return.
fn zero_moves<U>(
    p: &Program<U>,
    calls: &Vec<(u32, usize)>,
    k: usize,
    pre: Option<u32>,
    seen: &mut Vec<bool>,
    work: &mut Vec<usize>,
    accepted: &mut bool,
)
    requires
        k < p.insts@.len() <= 0x1000,
        old(seen)@.len() == 2 * p.insts@.len(),
    ensures
        final(seen)@.len() == 2 * p.insts@.len(),
        forall|j: int| 0 <= j < old(work)@.len() ==> #[trigger] final(work)@[j] == old(work)@[j],
        forall|j: int| old(work)@.len() <= j < final(work)@.len() ==> #[trigger] final(work)@[j] < 2 * p.insts@.len(),
        final(work)@.len() >= old(work)@.len(),
{
    let n = p.insts.len();
    // `ts` goes on in the current phase, `tp` in the second.
    let mut ts: Vec<usize> = Vec::new();
    let mut tp: Vec<usize> = Vec::new();
    match p.insts[k] {
        Inst::Char(_) | Inst::CharCaseless(..) | Inst::NotChar(_) | Inst::NotCharCaseless(..) | Inst::Any
        | Inst::AnyUnit | Inst::Class(_) | Inst::AnyNotNewline | Inst::Fail | Inst::Match => {},
        Inst::Literal(i) => {
            if (i as usize) >= p.literals.len() || p.literals[i as usize].len() == 0 {
                ts.push(k + 1);
            }
        },
        Inst::Jump(t) => ts.push(t as usize),
        Inst::Split { first, second } => {
            ts.push(first as usize);
            ts.push(second as usize);
        },
        Inst::Cond { no, .. } => {
            let arm = match pre {
                Some(g) => cond_r_arm(p, k, g),
                None => None,
            };
            match arm {
                Some(true) => ts.push(k + 1),
                Some(false) => ts.push(no as usize),
                None => {
                    ts.push(k + 1);
                    ts.push(no as usize);
                },
            }
        },
        Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => {
            ts.push(k + 1);
            ts.push(exit as usize);
        },
        Inst::RepeatOne { min, .. } => {
            if min == 0 {
                ts.push(k + 2);
            }
        },
        Inst::LookStart { end, cond_no, .. } => {
            ts.push(k + 1);
            if (end as usize) < n {
                ts.push(end as usize + 1);
            }
            // An assertion condition's "no" branch (refused beside
            // recursion today, `vm::bt::bt_scan`'s `lc && rec` arm).
            if let Some(no) = cond_no {
                ts.push(no as usize);
            }
        },
        // A call goes into its group only: it comes back to `k + 1` only
        // through a return, its group's `GroupEnd` or an `(*ACCEPT)`,
        // whose arcs below reach `k + 1` (BT-recurse-loop, R3).
        Inst::Recurse { target, .. } => {
            tp.push(target as usize);
        },
        Inst::GroupEnd { group } => {
            match pre {
                // In the first phase the call the search began in is the
                // innermost open one: its group's end returns from it,
                // which no path to a call it is still open at takes, and
                // another group's end goes on inline (BT-recurse-loop,
                // R2).
                Some(g) => {
                    if group != g {
                        ts.push(k + 1);
                    }
                },
                None => {
                    ts.push(k + 1);
                    let mut j = 0;
                    while j < calls.len()
                        invariant
                            n == p.insts@.len() <= 0x1000,
                            k < n,
                        decreases calls@.len() - j,
                    {
                        let (h, after) = calls[j];
                        if h == group {
                            tp.push(after);
                        }
                        j += 1;
                    }
                },
            }
        },
        // An `(*ACCEPT)` outside a lookaround goes to the innermost open
        // call's group end and returns from it (`vm::verbs::accept_to`):
        // in the second phase that call may be any, so it may come back
        // after every call. In the first it is the call the search began
        // in, which no path to a call it is still open at leaves; inside
        // a lookaround it ends the assertion, past whose end the
        // `LookStart` already goes on. Once one `(*ACCEPT)` has pushed
        // every call's after, another pushes nothing new, and `accepted`
        // skips it.
        Inst::Verb { verb: crate::vm::prog::Verb::Accept, .. } => {
            ts.push(k + 1);
            if pre.is_none() && !*accepted {
                *accepted = true;
                let mut j = 0;
                while j < calls.len()
                    invariant
                        n == p.insts@.len() <= 0x1000,
                        k < n,
                    decreases calls@.len() - j,
                {
                    let (_, after) = calls[j];
                    tp.push(after);
                    j += 1;
                }
            }
        },
        _ => ts.push(k + 1),
    }
    // The current phase's offset, then the second's.
    let here: usize = if pre.is_some() { 0 } else { n };
    let mut i = 0;
    while i < ts.len()
        invariant
            seen@.len() == 2 * p.insts@.len(),
            n == p.insts@.len() <= 0x1000,
            here <= n,
            work@.len() >= old(work)@.len(),
            forall|j: int| 0 <= j < old(work)@.len() ==> #[trigger] work@[j] == old(work)@[j],
            forall|j: int| old(work)@.len() <= j < work@.len() ==> #[trigger] work@[j] < 2 * n,
        decreases ts@.len() - i,
    {
        let t = ts[i];
        if t < n && !seen[here + t] {
            seen.set(here + t, true);
            work.push(here + t);
        }
        i += 1;
    }
    let mut i = 0;
    while i < tp.len()
        invariant
            seen@.len() == 2 * p.insts@.len(),
            n == p.insts@.len() <= 0x1000,
            work@.len() >= old(work)@.len(),
            forall|j: int| 0 <= j < old(work)@.len() ==> #[trigger] work@[j] == old(work)@[j],
            forall|j: int| old(work)@.len() <= j < work@.len() ==> #[trigger] work@[j] < 2 * n,
        decreases tp@.len() - i,
    {
        let t = tp[i];
        if t < n && !seen[n + t] {
            seen.set(n + t, true);
            work.push(n + t);
        }
        i += 1;
    }
}

/// Whether no call into a group can be reached from the group's first
/// instruction without consuming a unit ([`zero_moves`]), so that no
/// recursion can come back into its group at the position it entered it
/// at: the VM's recursion loop check (`PCRE2_ERROR_RECURSELOOP`), which
/// the state model does not take, never fires, and the native code's
/// answers are the VM's. Programs where it might are left to the VM
/// (BT-recurse). No proof rests on it: refusing is always sound.
///
/// A position goes back only inside a lookbehind's body, and comes back
/// to where the lookbehind began at its end. A call inside a lookbehind's
/// body is taken only when its group's call makes no further call
/// ([`leaf`], [`lb_leaf`], BT-recurse-lb; BT-recurse-cut refused every
/// such call). Then the loop check cannot fire at such a call: its group
/// is active only inside a call of it, which runs no call, so the group
/// is not active where the call runs (were the lookbehind inside the
/// group, the search from the group's entry would reach the call). Nor
/// at any other call: no call runs while the position stands behind a
/// lookbehind's start except those leaf calls, so the units a path
/// consumes outside lookbehinds' bodies still keep each other call at or
/// past where the path began, and [`zero_moves`] follows every
/// lookbehind past its end as before.
///
/// A recursion condition (BT-cond-R, #1794) reached from the group's
/// entry before any further call is entered or returned from answers
/// over the call the search began in, the innermost open one: `(?(R)`
/// holds, `(?(Rn)` holds exactly when n is that call's group, and
/// `(?(R&name)` when the group is in the list, so the search follows only
/// that arm there ([`zero_moves`]' first phase). Past a call or a return
/// the innermost open call may be another, and both arms are followed.
///
/// Why the search finds every loop (BT-recurse-loop, #1862). Say the
/// check fires at a call X into group g at position P: the innermost open
/// call into g, C, was entered at P too. X runs inside C, so the path the
/// run took from C's entry to X never returns from C. Along it the
/// position goes back only where a lookbehind begins and where a
/// lookaround ends, to where the lookaround began; X is not inside an
/// open lookbehind (a lookbehind's calls are leaves, above). So once
/// each lookaround the path runs to its end is taken as one net empty
/// step (`LookStart`'s arc past the end), every step of it stands at P:
/// it consumes nothing, and each call it runs to its return came back
/// empty.
/// Such a call is a move into its group, the callee's own empty path, and
/// its return: the group's `GroupEnd`, whose second-phase arcs reach the
/// instruction after every call into the group, or an `(*ACCEPT)`, whose
/// second-phase arcs reach the instruction after every call. So the
/// search needs no arc that steps over a call (R3): a call into a group
/// that always consumes never comes back without consuming. Until the
/// path first enters or leaves a further call, C is the innermost open
/// call, so a `GroupEnd` there returns from C if it is g's (which the
/// path never does, so the first phase ends the path there, R2) and goes
/// on inline otherwise (the VM's `group_end` returns only from the
/// innermost call), and an `(*ACCEPT)` outside a lookaround returns from
/// C. Each call on the path between C and X is entered at P from a path
/// of the same kind, so the search from C's target reaches X, which is a
/// call into g, and refuses.
///
/// Its cost: a program with more than 255 calls and called groups' ends
/// is refused first (the layout gives each a site, and has at most 255,
/// `btrecurse::rec_sites`); otherwise each call's search visits each
/// instruction at most twice (once in each phase), and each `GroupEnd` it
/// visits in the second phase, and the first `(*ACCEPT)` it visits there,
/// reads the list of calls once, so with `n <= 0x1000` instructions and
/// at most 255 calls and ends the whole check is under
/// `2 * 255 * (0x1000 + 256 * 255)` steps, and the leaf searches of the
/// calls inside lookbehinds under `255 * 0x1000` more.
pub(crate) fn rec_loop_free<U>(p: &Program<U>) -> (r: bool)
    ensures
        r ==> lb_leaf(*p),
{
    let n = p.insts.len();
    if n > 0x1000 {
        return false;
    }
    // The calls (each's group and the instruction after it), and the
    // bound on calls and ends.
    let mut calls: Vec<(u32, usize)> = Vec::new();
    let mut recs: usize = 0;
    let mut j = 0;
    while j < n
        invariant
            n == p.insts@.len() <= 0x1000,
            recs <= j,
        decreases n - j,
    {
        match p.insts[j] {
            Inst::Recurse { group, .. } => {
                calls.push((group, j + 1));
                recs += 1;
            },
            Inst::GroupEnd { .. } => {
                recs += 1;
            },
            _ => {},
        }
        j += 1;
    }
    if recs > 255 {
        return false;
    }
    // A call inside a lookbehind's body, where the position may stand
    // behind where the body's path began, so that a unit consumed there
    // does not keep the call off its group's entry position: taken only
    // when its group's call makes no further call (BT-recurse-lb).
    // `behind` is the end of the outermost lookbehind open at `j`, or 0.
    let mut behind: usize = 0;
    let mut j = 0;
    while j < n
        invariant
            n == p.insts@.len() <= 0x1000,
            j <= n,
            forall|i: int| 0 <= i < j ==> #[trigger] behind_end(*p, i) <= behind as int,
            forall|i: int| 0 <= i < j ==> #[trigger] lb_call_ok(*p, i),
        decreases n - j,
    {
        match p.insts[j] {
            Inst::Recurse { group, target, .. } => {
                if j < behind {
                    if !leaf_x(p, group, target as usize) {
                        return false;
                    }
                } else {
                    proof {
                        assert(!in_behind(*p, j as int));
                    }
                }
            },
            Inst::LookStart { look, end, .. } => {
                if let crate::vm::prog::LookKind::Behind { .. } = look.kind {
                    if end as usize > behind {
                        behind = end as usize;
                    }
                }
            },
            _ => {},
        }
        proof {
            assert(lb_call_ok(*p, j as int));
            assert(behind_end(*p, j as int) <= behind as int);
        }
        j += 1;
    }
    proof {
        assert(lb_leaf(*p));
    }
    let mut c = 0;
    while c < n
        invariant
            n == p.insts@.len() <= 0x1000,
            lb_leaf(*p),
        decreases n - c,
    {
        if let Inst::Recurse { group, target, .. } = p.insts[c] {
            let t = target as usize;
            if t >= n {
                return false;
            }
            // Both phases' marks: `j` in the first, `n + j` in the second
            // ([`zero_moves`]).
            let mut seen: Vec<bool> = Vec::new();
            while seen.len() < 2 * n
                invariant
                    n == p.insts@.len() <= 0x1000,
                    seen@.len() <= 2 * n,
                    lb_leaf(*p),
                decreases 2 * n - seen@.len(),
            {
                seen.push(false);
            }
            seen.set(t, true);
            let mut work: Vec<usize> = Vec::new();
            work.push(t);
            let mut steps: usize = 0;
            let mut accepted = false;
            while work.len() > 0
                invariant
                    n == p.insts@.len() <= 0x1000,
                    lb_leaf(*p),
                    seen@.len() == 2 * n,
                    steps <= 2 * n + 1,
                    forall|j: int| 0 <= j < work@.len() ==> #[trigger] work@[j] < 2 * n,
                decreases 2 * n + 1 - steps,
            {
                if steps > 2 * n {
                    return false;
                }
                steps += 1;
                let w = match work.pop() {
                    Some(w) => w,
                    None => return false,
                };
                let (k, pre) = if w < n { (w, Some(group)) } else { (w - n, None) };
                if let Inst::Recurse { group: h, .. } = p.insts[k] {
                    if h == group {
                        return false;
                    }
                }
                zero_moves(p, &calls, k, pre, &mut seen, &mut work, &mut accepted);
            }
        }
        c += 1;
    }
    true
}

/// Whether control goes on from `k` to `t` in `k`'s own call level, as
/// [`level_moves`] follows it: every move but a call's into its group,
/// which steps over the call to the instruction after it, and a
/// `GroupEnd`'s return. A backtrack resumes at a move's other target, a
/// failed negative lookaround's body goes past its end, and a failed
/// assertion condition's body goes to its "no" branch (`cond_no`, a
/// move of its own here although `vm::bt::bt_scan` refuses an assertion
/// condition beside recursion today, its `lc && rec` arm). With no verb
/// that jumps (an `(*ACCEPT)`, which `bt_scan` refuses beside recursion,
/// its `acc && rec` arm), these are all the instructions a call level
/// runs.
pub(crate) open spec fn level_to<U>(p: Program<U>, k: int, t: int) -> bool {
    match p.insts@[k] {
        Inst::Fail | Inst::Match => false,
        Inst::Jump(x) => t == x as int,
        Inst::Split { first, second } => t == first as int || t == second as int,
        Inst::Cond { no, .. } => t == k + 1 || t == no as int,
        Inst::Repeat { exit, .. } => t == k + 1 || t == exit as int,
        Inst::NullCheck { exit, .. } => t == k + 1 || t == exit as int,
        Inst::RepeatOne { .. } => t == k + 2,
        Inst::LookStart { end, cond_no, .. } => t == k + 1 || t == end as int + 1 || match cond_no {
            Some(no) => t == no as int,
            None => false,
        },
        _ => t == k + 1,
    }
}

/// The instructions control goes on to from `k` in its own call level
/// ([`level_to`]), marked in `seen` and, where not marked before,
/// pushed onto `work`.
fn level_moves<U>(p: &Program<U>, k: usize, seen: &mut Vec<bool>, work: &mut Vec<usize>)
    requires
        k < p.insts@.len() <= 0x1000,
        old(seen)@.len() == p.insts@.len(),
    ensures
        final(seen)@.len() == p.insts@.len(),
        forall|j: int| 0 <= j < old(work)@.len() ==> #[trigger] final(work)@[j] == old(work)@[j],
        forall|j: int| old(work)@.len() <= j < final(work)@.len() ==> #[trigger] final(work)@[j] < p.insts@.len(),
        final(work)@.len() >= old(work)@.len(),
        forall|j: int| 0 <= j < p.insts@.len() && #[trigger] old(seen)@[j] ==> final(seen)@[j],
        forall|j: int|
            0 <= j < p.insts@.len() && #[trigger] final(seen)@[j] && !old(seen)@[j] ==> final(work)@.contains(j as usize),
        forall|t: int| 0 <= t < p.insts@.len() && #[trigger] level_to(*p, k as int, t) ==> final(seen)@[t],
{
    let n = p.insts.len();
    let mut ts: Vec<usize> = Vec::new();
    match p.insts[k] {
        Inst::Fail | Inst::Match => {},
        Inst::Jump(t) => ts.push(t as usize),
        Inst::Split { first, second } => {
            ts.push(first as usize);
            ts.push(second as usize);
        },
        Inst::Cond { no, .. } => {
            ts.push(k + 1);
            ts.push(no as usize);
        },
        Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => {
            ts.push(k + 1);
            ts.push(exit as usize);
        },
        Inst::RepeatOne { .. } => ts.push(k + 2),
        Inst::LookStart { end, cond_no, .. } => {
            ts.push(k + 1);
            if (end as usize) < n {
                ts.push(end as usize + 1);
            }
            if let Some(no) = cond_no {
                ts.push(no as usize);
            }
        },
        _ => ts.push(k + 1),
    }
    // Every move in the current level is a target in `ts`.
    assert forall|t: int| 0 <= t < n && #[trigger] level_to(*p, k as int, t) implies ts@.contains(t as usize) by {
        if ts@.len() > 0 && ts@[0] as int == t {
            assert(ts@[0] == t as usize);
        } else if ts@.len() > 1 && ts@[1] as int == t {
            assert(ts@[1] == t as usize);
        } else if ts@.len() > 2 && ts@[2] as int == t {
            assert(ts@[2] == t as usize);
        }
    }
    let mut i = 0;
    while i < ts.len()
        invariant
            seen@.len() == p.insts@.len(),
            n == p.insts@.len(),
            work@.len() >= old(work)@.len(),
            forall|j: int| 0 <= j < old(work)@.len() ==> #[trigger] work@[j] == old(work)@[j],
            forall|j: int| old(work)@.len() <= j < work@.len() ==> #[trigger] work@[j] < n,
            forall|j: int| 0 <= j < n && #[trigger] old(seen)@[j] ==> seen@[j],
            forall|j: int| 0 <= j < n && #[trigger] seen@[j] && !old(seen)@[j] ==> work@.contains(j as usize),
            forall|m: int| 0 <= m < i && #[trigger] ts@[m] < n ==> seen@[ts@[m] as int],
        decreases ts@.len() - i,
    {
        let t = ts[i];
        if t < n && !seen[t] {
            let ghost w0 = work@;
            seen.set(t, true);
            work.push(t);
            proof {
                assert(work@ == w0.push(t));
                assert(work@[w0.len() as int] == t);
                assert forall|x: usize| #[trigger] w0.contains(x) implies work@.contains(x) by {
                    let m = choose|m: int| 0 <= m < w0.len() && w0[m] == x;
                    assert(work@[m] == x);
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|t: int| 0 <= t < n && #[trigger] level_to(*p, k as int, t) implies seen@[t] by {
            assert(ts@.contains(t as usize));
            let m = choose|m: int| 0 <= m < ts@.len() && ts@[m] == t as usize;
            assert(ts@[m] < n);
        }
    }
}

/// Whether instruction `k` is a `GroupEnd` of group `g`: in a call of
/// `g` that makes no further call, `g`'s recursion is the innermost, so
/// there the call returns.
pub(crate) open spec fn ends_g<U>(p: Program<U>, k: int, g: u32) -> bool {
    match p.insts@[k] {
        Inst::GroupEnd { group } => group == g,
        _ => false,
    }
}

/// `s` marks instruction `t` and every instruction a call level entered
/// at `t` goes on to ([`level_to`]) before a `GroupEnd` of `g`, and no
/// marked instruction is a call: a call of `g` whose target is `t` runs
/// only marked instructions, so it makes no further call (BT-recurse-lb).
pub(crate) open spec fn leaf_set<U>(p: Program<U>, g: u32, t: int, s: Seq<bool>) -> bool {
    &&& s.len() == p.insts@.len()
    &&& 0 <= t < s.len()
    &&& s[t]
    &&& forall|k: int, u: int|
        0 <= k < s.len() && 0 <= u < s.len() && s[k] && !ends_g(p, k, g) && #[trigger] level_to(p, k, u) ==> s[u]
    &&& forall|k: int| 0 <= k < s.len() && #[trigger] s[k] ==> !(p.insts@[k] is Recurse)
}

/// A call of group `g` at target `t` makes no further call.
pub(crate) open spec fn leaf<U>(p: Program<U>, g: u32, t: int) -> bool {
    exists|s: Seq<bool>| leaf_set(p, g, t, s)
}

/// The end of the lookbehind whose `LookStart` is instruction `i`, or 0.
pub(crate) open spec fn behind_end<U>(p: Program<U>, i: int) -> int {
    match p.insts@[i] {
        Inst::LookStart { look, end, .. } => match look.kind {
            crate::vm::prog::LookKind::Behind { .. } => end as int,
            _ => 0,
        },
        _ => 0,
    }
}

/// Instruction `j` lies inside a lookbehind's body.
pub(crate) open spec fn in_behind<U>(p: Program<U>, j: int) -> bool {
    exists|i: int| 0 <= i < j && j < #[trigger] behind_end(p, i)
}

/// A call at `j` inside a lookbehind's body makes no further call.
pub(crate) open spec fn lb_call_ok<U>(p: Program<U>, j: int) -> bool {
    in_behind(p, j) ==> match p.insts@[j] {
        Inst::Recurse { group, target, .. } => leaf(p, group, target as int),
        _ => true,
    }
}

/// Every call inside a lookbehind's body makes no further call
/// (BT-recurse-lb, [`rec_loop_free`]).
pub(crate) open spec fn lb_leaf<U>(p: Program<U>) -> bool {
    forall|j: int| 0 <= j < p.insts@.len() ==> #[trigger] lb_call_ok(p, j)
}

/// Whether a call of group `g` whose target is `t` makes no further call
/// ([`leaf`]): a search of the call's level from `t` ([`level_moves`]),
/// stopping at `g`'s `GroupEnd`s, finds no call. Its cost: each
/// instruction is visited at most once.
fn leaf_x<U>(p: &Program<U>, g: u32, t: usize) -> (r: bool)
    requires
        p.insts@.len() <= 0x1000,
    ensures
        r ==> leaf(*p, g, t as int),
{
    let n = p.insts.len();
    if t >= n {
        return false;
    }
    let mut seen: Vec<bool> = Vec::new();
    while seen.len() < n
        invariant
            seen@.len() <= n,
            forall|i: int| 0 <= i < seen@.len() ==> !#[trigger] seen@[i],
        decreases n - seen@.len(),
    {
        seen.push(false);
    }
    seen.set(t, true);
    let mut work: Vec<usize> = Vec::new();
    work.push(t);
    let mut steps: usize = 0;
    proof {
        assert(work@[0] == t);
        assert(work@.contains(t));
    }
    while work.len() > 0
        invariant
            n == p.insts@.len() <= 0x1000,
            t < n,
            seen@.len() == n,
            seen@[t as int],
            steps <= n + 1,
            forall|j: int| 0 <= j < work@.len() ==> #[trigger] work@[j] < n,
            forall|k: int, u: int|
                0 <= k < n && 0 <= u < n && seen@[k] && !work@.contains(k as usize) && !ends_g(*p, k, g)
                    && #[trigger] level_to(*p, k, u) ==> seen@[u],
            forall|k: int|
                0 <= k < n && #[trigger] seen@[k] && !work@.contains(k as usize) ==> !(p.insts@[k] is Recurse),
        decreases n + 1 - steps,
    {
        if steps > n {
            return false;
        }
        steps += 1;
        let ghost w0 = work@;
        let ghost s0 = seen@;
        let k = match work.pop() {
            Some(k) => k,
            None => return false,
        };
        proof {
            assert(work@ == w0.drop_last());
            assert(k == w0.last());
            assert forall|x: usize| #[trigger] w0.contains(x) && x != k implies work@.contains(x) by {
                let m = choose|m: int| 0 <= m < w0.len() && w0[m] == x;
                assert(m < w0.len() - 1);
                assert(work@[m] == x);
            }
        }
        if let Inst::Recurse { .. } = p.insts[k] {
            return false;
        }
        let ends = match p.insts[k] {
            Inst::GroupEnd { group } => group == g,
            _ => false,
        };
        let ghost w1 = work@;
        if !ends {
            level_moves(p, k, &mut seen, &mut work);
        }
        proof {
            assert forall|x: usize| #[trigger] w1.contains(x) implies work@.contains(x) by {
                let m = choose|m: int| 0 <= m < w1.len() && w1[m] == x;
                assert(work@[m] == x);
            }
            assert forall|x: int| 0 <= x < n && #[trigger] seen@[x] && !work@.contains(x as usize) && x != k as int
                implies s0[x] && !w0.contains(x as usize) by {
                if !s0[x] {
                    assert(work@.contains(x as usize));
                }
                if w0.contains(x as usize) {
                    assert(w1.contains(x as usize));
                }
            }
            assert forall|x: int, u: int|
                0 <= x < n && 0 <= u < n && seen@[x] && !work@.contains(x as usize) && !ends_g(*p, x, g)
                    && #[trigger] level_to(*p, x, u) implies seen@[u] by {
                if x != k as int {
                    assert(s0[x] && !w0.contains(x as usize));
                    assert(s0[u]);
                }
            }
            assert forall|x: int| 0 <= x < n && #[trigger] seen@[x] && !work@.contains(x as usize) implies !(
            p.insts@[x] is Recurse) by {
                if x != k as int {
                    assert(s0[x] && !w0.contains(x as usize));
                }
            }
        }
    }
    proof {
        assert(leaf_set(*p, g, t as int, seen@));
    }
    true
}

/// A copy of `c`.
fn copy_x(c: &Vec<i64>) -> (r: Vec<i64>)
    ensures
        r@ == c@,
{
    let mut r: Vec<i64> = Vec::new();
    let mut i = 0;
    while i < c.len()
        invariant
            i <= c@.len(),
            r@ == c@.subrange(0, i as int),
        decreases c@.len() - i,
    {
        r.push(c[i]);
        i += 1;
        assert(r@ =~= c@.subrange(0, i as int));
    }
    assert(c@.subrange(0, c@.len() as int) =~= c@);
    r
}

/// The chain `d` on entering instruction `t`: with `t` a call's target,
/// the node of each group calling it pushed unless `d` holds it, in
/// `targets[t]`'s order, the groups ascending, so the outer first
/// (BT-rec-shared, #1843: `(?R)` and the group whose first instruction
/// is the program's first share instruction 0).
fn enter_x(targets: &Vec<Vec<u32>>, t: usize, d: Vec<i64>) -> (r: Vec<i64>)
    requires
        t < targets@.len(),
{
    let gs = &targets[t];
    let mut d = d;
    let mut i = 0;
    while i < gs.len()
        invariant
            i <= gs@.len(),
        decreases gs@.len() - i,
    {
        let x = gnode_x(gs[i]);
        if !has_x(&d, x) {
            d.push(x);
        }
        i += 1;
    }
    d
}

/// The groups `v` (ascending, distinct) with `g` among them.
fn add_group(v: &Vec<u32>, g: u32) -> (r: Vec<u32>) {
    let mut r: Vec<u32> = Vec::new();
    let mut put = false;
    let mut i = 0;
    while i < v.len()
        invariant
            i <= v@.len(),
        decreases v@.len() - i,
    {
        if !put && g <= v[i] {
            if g < v[i] {
                r.push(g);
            }
            put = true;
        }
        r.push(v[i]);
        i += 1;
    }
    if !put {
        r.push(g);
    }
    r
}

/// The moves from instruction `k` with the chain `c` (`chains` the map
/// built so far, `set` which of its entries are), as each target, the
/// chain it is entered from and whether the target's chain is exactly
/// that one (a lookaround's `LookEnd`); `None` where [`moves_x`] would
/// refuse. An opener's body is entered with the opener pushed, an
/// `AtomicEnd`'s successor from its `AtomicStart`'s chain, a `GroupEnd`'s
/// with its group's node dropped (BT-recurse-cut, as `vm::ref_model`'s
/// census mirror builds them).
fn succ_x<U>(p: &Program<U>, k: usize, c: &Vec<i64>, chains: &Vec<Vec<i64>>, set: &Vec<bool>) -> (r: Option<
    Vec<(usize, Vec<i64>, bool)>,
>)
    requires
        k < p.insts@.len() <= 0x1000,
        chains@.len() == set@.len() == p.insts@.len(),
{
    let mut r: Vec<(usize, Vec<i64>, bool)> = Vec::new();
    match p.insts[k] {
        Inst::Jump(t) => r.push((t as usize, copy_x(c), false)),
        Inst::Split { first, second } => {
            r.push((first as usize, copy_x(c), false));
            r.push((second as usize, copy_x(c), false));
        },
        Inst::Cond { no, .. } => {
            r.push((k + 1, copy_x(c), false));
            r.push((no as usize, copy_x(c), false));
        },
        Inst::Repeat { exit, .. } | Inst::NullCheck { exit, .. } => {
            r.push((k + 1, copy_x(c), false));
            r.push((exit as usize, copy_x(c), false));
        },
        Inst::Fail | Inst::Match | Inst::LookEnd => {},
        Inst::RepeatOne { .. } => r.push((k + 2, copy_x(c), false)),
        Inst::GroupEnd { group } => {
            let g = gnode_x(group);
            if has_x(c, g) {
                if c.len() == 0 || c[c.len() - 1] != g {
                    return None;
                }
                let mut d = copy_x(c);
                d.pop();
                r.push((k + 1, d, false));
            } else {
                r.push((k + 1, copy_x(c), false));
            }
        },
        Inst::AtomicStart => r.push((k + 1, push_x(c, k), false)),
        Inst::AtomicEnd => {
            if c.len() == 0 {
                return None;
            }
            let o = c[c.len() - 1];
            if o < 0 || o as usize >= p.insts.len() || !set[o as usize] {
                return None;
            }
            if !matches!(p.insts[o as usize], Inst::AtomicStart) {
                return None;
            }
            r.push((k + 1, copy_x(&chains[o as usize]), false));
        },
        Inst::LookStart { end, .. } => {
            if super::btenc::look_g_x(p, k) {
                r.push((k + 1, push_x(c, k), false));
                r.push((end as usize, push_x(c, k), true));
                if (end as usize) < p.insts.len() {
                    r.push((end as usize + 1, copy_x(c), false));
                }
            } else if super::btenc::look1_x(p, k) {
                r.push((k + 3, copy_x(c), false));
            }
        },
        Inst::Verb { .. } => {
            if super::btscope::verb_kind_x(p, k) != 0 {
                r.push((k + 1, copy_x(c), false));
            }
        },
        _ => r.push((k + 1, copy_x(c), false)),
    }
    Some(r)
}

/// A chain map for `p`, if following its moves builds one that
/// [`chain_check`] accepts: from instruction 0, then from each
/// instruction no move reached (a `(?(DEFINE)` group, a `{0}` item jumped
/// over) with the chain before it. An edge into a call's target, and such
/// a target reached no other way, opens its group's node, or the nodes
/// of every group calling it, outer first ([`enter_x`]).
pub(crate) fn chain_build<U>(p: &Program<U>) -> (r: Option<Vec<Vec<i64>>>)
    ensures
        r matches Some(ch) ==> chain_ok(*p, chv(ch@)) && chained(*p),
{
    let n = p.insts.len();
    if n > 0x1000 {
        return None;
    }
    let mut targets: Vec<Vec<u32>> = Vec::new();
    let mut ch: Vec<Vec<i64>> = Vec::new();
    let mut set: Vec<bool> = Vec::new();
    while targets.len() < n
        invariant
            targets@.len() == ch@.len() == set@.len() <= n,
        decreases n - targets@.len(),
    {
        targets.push(Vec::new());
        ch.push(Vec::new());
        set.push(false);
    }
    let mut k = 0;
    while k < n
        invariant
            n == p.insts@.len(),
            targets@.len() == n,
            k <= n,
        decreases n - k,
    {
        if let Inst::Recurse { group, target, .. } = p.insts[k] {
            if target as usize >= n {
                return None;
            }
            let gs = add_group(&targets[target as usize], group);
            targets.set(target as usize, gs);
        }
        k += 1;
    }
    let limit: usize = 4 * n + 8;
    let mut budget: usize = 0;
    let mut work: Vec<usize> = Vec::new();
    let mut s = 0;
    while s < n
        invariant
            n == p.insts@.len() <= 0x1000,
            targets@.len() == n && ch@.len() == n && set@.len() == n,
            s <= n,
            budget <= limit,
            limit == 4 * n + 8,
            forall|j: int| 0 <= j < work@.len() ==> #[trigger] work@[j] < n,
        decreases n - s,
    {
        if !set[s] {
            let before = if s > 0 && set[s - 1] {
                copy_x(&ch[s - 1])
            } else {
                Vec::new()
            };
            ch.set(s, enter_x(&targets, s, before));
            set.set(s, true);
            work.push(s);
            while work.len() > 0
                invariant
                    n == p.insts@.len() <= 0x1000,
                    targets@.len() == n && ch@.len() == n && set@.len() == n,
                    budget <= limit,
                    limit == 4 * n + 8,
                    forall|j: int| 0 <= j < work@.len() ==> #[trigger] work@[j] < n,
                decreases limit - budget,
            {
                if budget >= limit {
                    return None;
                }
                budget += 1;
                let k = match work.pop() {
                    Some(k) => k,
                    None => return None,
                };
                let c = copy_x(&ch[k]);
                let moves = match succ_x(p, k, &c, &ch, &set) {
                    Some(x) => x,
                    None => continue,
                };
                let mut m = 0;
                while m < moves.len()
                    invariant
                        n == p.insts@.len() <= 0x1000,
                        targets@.len() == n && ch@.len() == n && set@.len() == n,
                        forall|j: int| 0 <= j < work@.len() ==> #[trigger] work@[j] < n,
                    decreases moves@.len() - m,
                {
                    let t = moves[m].0;
                    if t < n && !set[t] {
                        let b = copy_x(&moves[m].1);
                        let d = if moves[m].2 {
                            b
                        } else {
                            enter_x(&targets, t, b)
                        };
                        ch.set(t, d);
                        set.set(t, true);
                        work.push(t);
                    }
                    m += 1;
                }
            }
        }
        s += 1;
    }
    if chain_check(p, &ch) {
        Some(ch)
    } else {
        None
    }
}

} // verus!
