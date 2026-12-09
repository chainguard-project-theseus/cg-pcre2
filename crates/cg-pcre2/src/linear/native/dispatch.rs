//! The class dispatches the emitter writes (`emit`), proved: a dispatch
//! planned from each class's target ([`plan`]) sends every class there.
//! A dispatch is either a search tree over the runs of consecutive classes
//! with one target (`cmp w9, #first; b.hs right` per split, `b target` per
//! leaf), or, when every class but a few shares one target, a compare per
//! other class (`cmp w9, #c; b.eq target`) and a `b` to the common one: the
//! two forms `a64::dispatch` and `a64::equality` emit, in the same order.
//!
//! [`emit`] writes a planned dispatch whose targets are known;
//! [`lemma_walk0`] says where the code's class walk (`sim::walk0_s`, and
//! through it `sim::walk0`) goes from it, for each class.

// Classes are below 256 and positions below `emit::EMIT_MAX`.
#![allow(clippy::cast_possible_truncation)]

use vstd::prelude::*;

use super::Program;
use super::check::Cond;
#[cfg(verus_keep_ghost)]
use super::check::Insn;
#[cfg(verus_keep_ghost)]
use super::check::{simm, wf, within};
#[cfg(verus_keep_ghost)]
use super::op::a64;
use super::op::{Op, Ops};
#[cfg(verus_keep_ghost)]
use super::sim::{lemma_rel19, lemma_rel26, rel19, rel26, walk, walk_s, walk0, walk0_s};
#[cfg(verus_keep_ghost)]
use super::templates::{class_index, from_program};
use super::validate::{rel19_exec, rel26_exec};

verus! {

/// The most classes [`plan`] compares one by one.
pub(crate) const EQ_CLASSES: usize = 4;

/// A class dispatch, laid out: by equality (`eq`: `cmp w9, #c; b.eq` for
/// each class `list` names, then `b` to `common`), or a search tree over
/// `list`'s runs of classes (each run's first class and its target).
/// Targets are indexes into the positions [`emit`] is given.
pub(crate) struct Disp {
    pub eq: bool,
    pub common: usize,
    pub list: Vec<(u8, usize)>,
}

/// `i` is in the subset the code may hold, and carries only what the
/// program allows (JS7): a path store's slot is one some edge of the
/// program saves, or slot 0 for a find program's returns.
pub(crate) open spec fn iok(i: Insn, p: Program) -> bool {
    wf(i) && from_program(i, p) && saved(i, p) && within(i, p.width_spec())
}

/// A store to a path slot is to one some edge of `p` saves (slot 0 too
/// for a find program's returns and resets).
pub(crate) open spec fn saved(i: Insn, p: Program) -> bool {
    match i {
        Insn::StrX2 { b, k } => b == 4 ==> super::sim::bit(super::saves_all(p), k as int),
        Insn::StrPath { k, .. } => k == 0 || super::sim::bit(super::saves_all(p), k as int),
        _ => true,
    }
}

/// Every instruction of `is` is [`iok`].
#[verifier::opaque]
pub(crate) open spec fn all_ok(is: Seq<Insn>, p: Program) -> bool {
    forall|q: int| 0 <= q < is.len() ==> iok(#[trigger] is[q], p)
}

/// `a` is the start of `b`.
#[verifier::opaque]
pub(crate) open spec fn prefix(a: Seq<Insn>, b: Seq<Insn>) -> bool {
    a.len() <= b.len() && forall|q: int| 0 <= q < a.len() ==> #[trigger] a[q] == b[q]
}

/// The words a tree over `n` runs takes.
pub(crate) open spec fn tsize(n: int) -> int {
    if n <= 0 {
        0
    } else {
        3 * n - 2
    }
}

/// The words `d` takes.
pub(crate) open spec fn dsize(d: Disp) -> int {
    if d.eq {
        2 * d.list@.len() + 1 as int
    } else {
        tsize(d.list@.len() as int)
    }
}

/// The classes `l` names rise.
pub(crate) open spec fn sorted(l: Seq<(u8, usize)>) -> bool {
    forall|j: int, k: int| 0 <= j < k < l.len() ==> (#[trigger] l[j]).0 < (#[trigger] l[k]).0
}

/// The run `j` of `l` holds class `c`.
pub(crate) open spec fn covers(l: Seq<(u8, usize)>, j: int, c: int) -> bool {
    &&& 0 <= j < l.len()
    &&& l[j].0 as int <= c
    &&& j + 1 == l.len() || c < l[j + 1].0 as int
}

/// The leaf the tree over runs `lo..hi` of `l` reaches for class `c`.
pub(crate) open spec fn tree_index(l: Seq<(u8, usize)>, c: int, lo: int, hi: int) -> int
    decreases hi - lo,
{
    if hi - lo <= 1 {
        lo
    } else {
        let mid = lo + (hi - lo) / 2;
        if c >= l[mid].0 as int {
            tree_index(l, c, mid, hi)
        } else {
            tree_index(l, c, lo, mid)
        }
    }
}

/// The first of `l`'s entries from `j` that names class `c` (its length
/// when none does).
pub(crate) open spec fn eq_index(l: Seq<(u8, usize)>, c: int, j: int) -> int
    decreases l.len() - j,
{
    if j >= l.len() || j < 0 {
        l.len() as int
    } else if l[j].0 as int == c {
        j
    } else {
        eq_index(l, c, j + 1)
    }
}

/// Where the equality dispatch over `l` sends class `c` from its `j`th
/// compare.
pub(crate) open spec fn eq_dest(l: Seq<(u8, usize)>, common: usize, pos: Seq<usize>, c: int, j: int) -> int {
    (if eq_index(l, c, j) < l.len() {
        pos[l[eq_index(l, c, j)].1 as int]
    } else {
        pos[common as int]
    }) as int
}

/// The target `d` sends class `c` to.
pub(crate) open spec fn target(d: Disp, c: int) -> usize {
    if d.eq {
        let k = eq_index(d.list@, c, 0);
        if k < d.list@.len() {
            d.list@[k].1
        } else {
            d.common
        }
    } else {
        d.list@[tree_index(d.list@, c, 0, d.list@.len() as int)].1
    }
}

/// `d` is a dispatch over `n` classes to targets below `m`.
pub(crate) open spec fn disp_wf(d: Disp, n: int, m: int) -> bool {
    &&& d.list@.len() <= n
    &&& sorted(d.list@)
    &&& forall|j: int| 0 <= j < d.list@.len() ==> (#[trigger] d.list@[j]).1 < m && (d.list@[j].0 as int) < n
    &&& d.eq ==> d.common < m
    &&& !d.eq ==> d.list@.len() >= 1 && d.list@[0].0 == 0
}

/// The tree over runs `lo..hi` of `l` at `q`, its targets at `pos`: a
/// leaf is `b` to its run's target; a split at `mid` is `cmp w9,
/// #first(mid); b.hs right`, the left half after it and the right half at
/// `right`.
pub(crate) open spec fn tree_at(is: Seq<Insn>, q: int, l: Seq<(u8, usize)>, pos: Seq<usize>, lo: int, hi: int) -> bool
    decreases hi - lo,
{
    if hi - lo <= 1 {
        &&& 0 <= q < is.len()
        &&& is[q] == (Insn::B { imm: rel26(q, pos[l[lo].1 as int] as int) })
    } else {
        let mid = lo + (hi - lo) / 2;
        let right = q + 2 + tsize(mid - lo);
        &&& 0 <= q
        &&& q + 1 < is.len()
        &&& is[q] == (Insn::CmpImm { n: 9, imm: l[mid].0 as u32 })
        &&& is[q + 1] == (Insn::BCond { cond: Cond::Hs, imm: rel19(q + 1, right) })
        &&& tree_at(is, q + 2, l, pos, lo, mid)
        &&& tree_at(is, right, l, pos, mid, hi)
    }
}

/// The equality dispatch over `l` at `q`, its targets at `pos`.
pub(crate) open spec fn eq_at(is: Seq<Insn>, q: int, l: Seq<(u8, usize)>, common: usize, pos: Seq<usize>) -> bool {
    &&& 0 <= q
    &&& q + 2 * l.len() < is.len()
    &&& forall|j: int|
        0 <= j < l.len() ==> is[q + 2 * j] == (Insn::CmpImm { n: 9, imm: (#[trigger] l[j]).0 as u32 }) && is[q + 2 * j + 1]
            == (Insn::BCond { cond: Cond::Eq, imm: rel19(q + 2 * j + 1, pos[l[j].1 as int] as int) })
    &&& is[q + 2 * l.len()] == (Insn::B { imm: rel26(q + 2 * l.len(), pos[common as int] as int) })
}

/// `d` at `q`, its targets at `pos`.
pub(crate) open spec fn disp_at(is: Seq<Insn>, q: int, d: Disp, pos: Seq<usize>) -> bool {
    if d.eq {
        eq_at(is, q, d.list@, d.common, pos)
    } else {
        d.list@.len() >= 1 && tree_at(is, q, d.list@, pos, 0, d.list@.len() as int)
    }
}

/// The positions `pos` names are within the code's range for branches.
pub(crate) open spec fn pos_ok(pos: Seq<usize>) -> bool {
    forall|k: int| 0 <= k < pos.len() ==> (#[trigger] pos[k]) < 0x7C00
}

/// `prefix` is transitive.
pub(crate) proof fn lemma_prefix_trans(a: Seq<Insn>, b: Seq<Insn>, c: Seq<Insn>)
    requires
        prefix(a, b),
        prefix(b, c),
    ensures
        prefix(a, c),
{
    reveal(prefix);
    assert forall|q: int| 0 <= q < a.len() implies #[trigger] a[q] == c[q] by {
        assert(a[q] == b[q]);
    }
}

/// Every code starts itself.
pub(crate) proof fn lemma_prefix_refl(a: Seq<Insn>)
    ensures
        prefix(a, a),
{
    reveal(prefix);
}

/// A code another starts has the same instruction at each of its words.
pub(crate) proof fn lemma_prefix_at(a: Seq<Insn>, b: Seq<Insn>, q: int)
    requires
        prefix(a, b),
        0 <= q < a.len(),
    ensures
        a[q] == b[q],
        a.len() <= b.len(),
{
    reveal(prefix);
}

/// Appends `o`, whose lowering is [`iok`], an operation of one word of a
/// kind x86-64 lowers, the landing pad only as the first.
pub(crate) fn put(is: &mut Ops, o: Op, Ghost(p): Ghost<Program>)
    requires
        all_ok(old(is)@, p),
        iok(a64(o), p),
        old(is).low(),
        super::op::x64::xkind(o),
        !super::op::multi(o),
        o is Entry ==> old(is)@.len() == 0,
    ensures
        final(is)@ == old(is)@.push(a64(o)),
        final(is).low(),
        all_ok(final(is)@, p),
        prefix(old(is)@, final(is)@),
{
    is.push(o);
    proof {
        reveal(all_ok);
        reveal(prefix);
        assert forall|q: int| 0 <= q < is@.len() implies iok(#[trigger] is@[q], p) by {
            if q < old(is)@.len() {
                assert(is@[q] == old(is)@[q]);
            }
        }
    }
}

/// A tree in `a` is one in any code `a` starts.
pub(crate) proof fn lemma_tree_ext(a: Seq<Insn>, b: Seq<Insn>, q: int, l: Seq<(u8, usize)>, pos: Seq<usize>, lo: int, hi: int)
    requires
        tree_at(a, q, l, pos, lo, hi),
        prefix(a, b),
    ensures
        tree_at(b, q, l, pos, lo, hi),
    decreases hi - lo,
{
    reveal(prefix);
    if hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        lemma_tree_ext(a, b, q + 2, l, pos, lo, mid);
        lemma_tree_ext(a, b, q + 2 + tsize(mid - lo), l, pos, mid, hi);
        assert(a[q] == b[q] && a[q + 1] == b[q + 1]);
    } else {
        assert(a[q] == b[q]);
    }
}

/// A dispatch in `a` is one in any code `a` starts.
pub(crate) proof fn lemma_disp_ext(a: Seq<Insn>, b: Seq<Insn>, q: int, d: Disp, pos: Seq<usize>)
    requires
        disp_at(a, q, d, pos),
        prefix(a, b),
    ensures
        disp_at(b, q, d, pos),
{
    reveal(prefix);
    if d.eq {
        let l = d.list@;
        assert forall|j: int| 0 <= j < l.len() implies b[q + 2 * j] == (Insn::CmpImm { n: 9, imm: (#[trigger] l[j]).0 as u32 })
            && b[q + 2 * j + 1] == (Insn::BCond { cond: Cond::Eq, imm: rel19(q + 2 * j + 1, pos[l[j].1 as int] as int) }) by {
            assert(a[q + 2 * j] == b[q + 2 * j] && a[q + 2 * j + 1] == b[q + 2 * j + 1]);
        }
        assert(a[q + 2 * l.len()] == b[q + 2 * l.len()]);
    } else {
        lemma_tree_ext(a, b, q, d.list@, pos, 0, d.list@.len() as int);
    }
}

/// The tree's leaf for a class within runs `lo..hi` is the run that holds
/// it.
pub(crate) proof fn lemma_tree_index(l: Seq<(u8, usize)>, c: int, lo: int, hi: int)
    requires
        sorted(l),
        0 <= lo < hi <= l.len(),
        l[lo].0 as int <= c,
        hi == l.len() || c < l[hi].0 as int,
    ensures
        lo <= tree_index(l, c, lo, hi) < hi,
        covers(l, tree_index(l, c, lo, hi), c),
    decreases hi - lo,
{
    if hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if c >= l[mid].0 as int {
            lemma_tree_index(l, c, mid, hi);
        } else {
            lemma_tree_index(l, c, lo, mid);
        }
    }
}

/// A walk that ends with more fuel ends there with any more.
pub(crate) proof fn lemma_walk_s_mono(is: Seq<Insn>, pc: int, c: int, fa: int, fb: int, f: nat, g: nat, stop: int)
    requires
        walk_s(is, pc, c, fa, fb, f, stop) is Some,
        f <= g,
    ensures
        walk_s(is, pc, c, fa, fb, g, stop) == walk_s(is, pc, c, fa, fb, f, stop),
    decreases f,
{
    if pc != stop && 0 <= pc < is.len() {
        match is[pc] {
            Insn::CmpImm { n, imm } => if n == 9 {
                lemma_walk_s_mono(is, pc + 1, c, c, imm as int, (f - 1) as nat, (g - 1) as nat, stop);
            },
            Insn::BCond { cond, imm } => {
                let tk = match cond {
                    Cond::Eq => fa == fb,
                    Cond::Ne => fa != fb,
                    Cond::Hs => fa >= fb,
                    Cond::Lo => fa < fb,
                    Cond::Hi => fa > fb,
                    Cond::Ls => fa <= fb,
                };
                lemma_walk_s_mono(is, if tk { pc + simm(imm, 19) } else { pc + 1 }, c, fa, fb, (f - 1) as nat, (g - 1) as nat, stop);
            },
            Insn::B { imm } => {
                lemma_walk_s_mono(is, pc + simm(imm, 26), c, fa, fb, (f - 1) as nat, (g - 1) as nat, stop);
            },
            _ => {},
        }
    }
}

/// [`lemma_walk_s_mono`] for the walk before any compare.
pub(crate) proof fn lemma_walk0_s_mono(is: Seq<Insn>, pc: int, c: int, f: nat, g: nat, stop: int)
    requires
        walk0_s(is, pc, c, f, stop) is Some,
        f <= g,
    ensures
        walk0_s(is, pc, c, g, stop) == walk0_s(is, pc, c, f, stop),
    decreases f,
{
    if pc != stop && 0 <= pc < is.len() {
        match is[pc] {
            Insn::CmpImm { n, imm } => if n == 9 {
                lemma_walk_s_mono(is, pc + 1, c, c, imm as int, (f - 1) as nat, (g - 1) as nat, stop);
            },
            Insn::B { imm } => {
                lemma_walk0_s_mono(is, pc + simm(imm, 26), c, (f - 1) as nat, (g - 1) as nat, stop);
            },
            _ => {},
        }
    }
}

/// A stopping walk that cannot stop is the plain walk.
pub(crate) proof fn lemma_walk_s_free(is: Seq<Insn>, pc: int, c: int, fa: int, fb: int, f: nat)
    ensures
        walk_s(is, pc, c, fa, fb, f, -1) == walk(is, pc, c, fa, fb, f),
    decreases f,
{
    if f > 0 && 0 <= pc < is.len() {
        match is[pc] {
            Insn::CmpImm { n, imm } => if n == 9 {
                lemma_walk_s_free(is, pc + 1, c, c, imm as int, (f - 1) as nat);
            },
            Insn::BCond { cond, imm } => {
                let tk = match cond {
                    Cond::Eq => fa == fb,
                    Cond::Ne => fa != fb,
                    Cond::Hs => fa >= fb,
                    Cond::Lo => fa < fb,
                    Cond::Hi => fa > fb,
                    Cond::Ls => fa <= fb,
                };
                lemma_walk_s_free(is, if tk { pc + simm(imm, 19) } else { pc + 1 }, c, fa, fb, (f - 1) as nat);
            },
            Insn::B { imm } => {
                lemma_walk_s_free(is, pc + simm(imm, 26), c, fa, fb, (f - 1) as nat);
            },
            _ => {},
        }
    }
}

/// [`lemma_walk_s_free`] for the walk before any compare.
pub(crate) proof fn lemma_walk0_s_free(is: Seq<Insn>, pc: int, c: int, f: nat)
    ensures
        walk0_s(is, pc, c, f, -1) == walk0(is, pc, c, f),
    decreases f,
{
    if f > 0 && 0 <= pc < is.len() {
        match is[pc] {
            Insn::CmpImm { n, imm } => if n == 9 {
                lemma_walk_s_free(is, pc + 1, c, c, imm as int, (f - 1) as nat);
            },
            Insn::B { imm } => {
                lemma_walk0_s_free(is, pc + simm(imm, 26), c, (f - 1) as nat);
            },
            _ => {},
        }
    }
}

/// The class walk through a tree reaches its leaf's target, and goes on
/// from there as the target's walk does.
pub(crate) proof fn lemma_tree_walk(
    is: Seq<Insn>,
    q: int,
    l: Seq<(u8, usize)>,
    pos: Seq<usize>,
    lo: int,
    hi: int,
    c: int,
    f: nat,
    stop: int,
    r: int,
)
    requires
        is.len() <= 0x8000,
        tree_at(is, q, l, pos, lo, hi),
        0 <= lo < hi <= l.len(),
        l.len() <= 256,
        forall|j: int| 0 <= j < l.len() ==> (#[trigger] l[j]).1 < pos.len(),
        pos_ok(pos),
        !(q <= stop < q + tsize(hi - lo)),
        forall|fa: int, fb: int| #[trigger] walk_s(is, pos[l[tree_index(l, c, lo, hi)].1 as int] as int, c, fa, fb, f, stop) == Some(r),
    ensures
        forall|fa: int, fb: int| #[trigger] walk_s(is, q, c, fa, fb, (f + tsize(hi - lo)) as nat, stop) == Some(r),
    decreases hi - lo,
{
    if hi - lo <= 1 {
        let t = pos[l[lo].1 as int] as int;
        lemma_rel26(q, t);
        assert forall|fa: int, fb: int| #[trigger] walk_s(is, q, c, fa, fb, (f + tsize(hi - lo)) as nat, stop) == Some(r) by {
            assert(walk_s(is, q, c, fa, fb, f + 1, stop) == walk_s(is, t, c, fa, fb, f, stop));
        }
    } else {
        let mid = lo + (hi - lo) / 2;
        let right = q + 2 + tsize(mid - lo);
        let imm = l[mid].0 as u32;
        let big = (f + tsize(hi - lo)) as nat;
        lemma_rel19(q + 1, right);
        if c >= l[mid].0 as int {
            assert(tree_index(l, c, lo, hi) == tree_index(l, c, mid, hi));
            lemma_tree_walk(is, right, l, pos, mid, hi, c, f, stop, r);
            assert forall|fa: int, fb: int| #[trigger] walk_s(is, q, c, fa, fb, big, stop) == Some(r) by {
                lemma_walk_s_mono(is, right, c, c, imm as int, (f + tsize(hi - mid)) as nat, (big - 2) as nat, stop);
                assert(walk_s(is, q + 1, c, c, imm as int, (big - 1) as nat, stop) == walk_s(
                    is,
                    right,
                    c,
                    c,
                    imm as int,
                    (big - 2) as nat,
                    stop,
                ));
            }
        } else {
            assert(tree_index(l, c, lo, hi) == tree_index(l, c, lo, mid));
            lemma_tree_walk(is, q + 2, l, pos, lo, mid, c, f, stop, r);
            assert forall|fa: int, fb: int| #[trigger] walk_s(is, q, c, fa, fb, big, stop) == Some(r) by {
                lemma_walk_s_mono(is, q + 2, c, c, imm as int, (f + tsize(mid - lo)) as nat, (big - 2) as nat, stop);
                assert(walk_s(is, q + 1, c, c, imm as int, (big - 1) as nat, stop) == walk_s(
                    is,
                    q + 2,
                    c,
                    c,
                    imm as int,
                    (big - 2) as nat,
                    stop,
                ));
            }
        }
    }
}

/// The class walk through an equality dispatch from its `j`th compare
/// reaches the target of the first entry from `j` naming the class, or
/// the common one.
pub(crate) proof fn lemma_eq_walk(
    is: Seq<Insn>,
    q: int,
    l: Seq<(u8, usize)>,
    common: usize,
    pos: Seq<usize>,
    j: int,
    c: int,
    f: nat,
    stop: int,
    r: int,
)
    requires
        is.len() <= 0x8000,
        eq_at(is, q, l, common, pos),
        0 <= j <= l.len(),
        forall|k: int| 0 <= k < l.len() ==> (#[trigger] l[k]).1 < pos.len(),
        common < pos.len(),
        pos_ok(pos),
        !(q <= stop < q + 2 * l.len() + 1),
        forall|fa: int, fb: int|
            #[trigger] walk_s(
                is,
                eq_dest(l, common, pos, c, j),
                c,
                fa,
                fb,
                f,
                stop,
            ) == Some(r),
    ensures
        forall|fa: int, fb: int| #[trigger] walk_s(is, q + 2 * j, c, fa, fb, (f + 2 * (l.len() - j) + 1) as nat, stop) == Some(r),
    decreases l.len() - j,
{
    let big = (f + 2 * (l.len() - j) + 1) as nat;
    if j == l.len() {
        let t = pos[common as int] as int;
        lemma_rel26(q + 2 * l.len(), t);
        assert(eq_index(l, c, j) == l.len());
        assert(eq_dest(l, common, pos, c, j) == t);
        assert(is[q + 2 * j] == (Insn::B { imm: rel26(q + 2 * j, t) }));
        assert forall|fa: int, fb: int| #[trigger] walk_s(is, q + 2 * j, c, fa, fb, big, stop) == Some(r) by {
            assert(walk_s(is, q + 2 * j, c, fa, fb, big, stop) == walk_s(is, t, c, fa, fb, f, stop));
        }
    } else {
        let imm = l[j].0 as u32;
        let t = pos[l[j].1 as int] as int;
        assert(is[q + 2 * j] == (Insn::CmpImm { n: 9, imm }));
        assert(is[q + 2 * j + 1] == (Insn::BCond { cond: Cond::Eq, imm: rel19(q + 2 * j + 1, t) }));
        lemma_rel19(q + 2 * j + 1, t);
        if l[j].0 as int == c {
            assert(eq_index(l, c, j) == j);
            assert(eq_dest(l, common, pos, c, j) == t);
            assert forall|fa: int, fb: int| #[trigger] walk_s(is, q + 2 * j, c, fa, fb, big, stop) == Some(r) by {
                lemma_walk_s_mono(is, t, c, c, imm as int, f, (big - 2) as nat, stop);
                assert(walk_s(is, q + 2 * j + 1, c, c, imm as int, (big - 1) as nat, stop) == walk_s(
                    is,
                    t,
                    c,
                    c,
                    imm as int,
                    (big - 2) as nat,
                    stop,
                ));
            }
        } else {
            assert(eq_index(l, c, j) == eq_index(l, c, j + 1));
            assert(eq_dest(l, common, pos, c, j) == eq_dest(l, common, pos, c, j + 1));
            lemma_eq_walk(is, q, l, common, pos, j + 1, c, f, stop, r);
            assert forall|fa: int, fb: int| #[trigger] walk_s(is, q + 2 * j, c, fa, fb, big, stop) == Some(r) by {
                assert(q + 2 * j + 2 == q + 2 * (j + 1));
                assert(walk_s(is, q + 2 * j + 1, c, c, imm as int, (big - 1) as nat, stop) == walk_s(
                    is,
                    q + 2 * (j + 1),
                    c,
                    c,
                    imm as int,
                    (big - 2) as nat,
                    stop,
                ));
            }
        }
    }
}

/// Where the class walk from a dispatch goes for class `c`: on as from
/// its target, which `d` planned for it.
pub(crate) proof fn lemma_walk0(is: Seq<Insn>, q: int, d: Disp, pos: Seq<usize>, n: int, c: int, f: nat, stop: int, r: int)
    requires
        is.len() <= 0x8000,
        disp_at(is, q, d, pos),
        disp_wf(d, n, pos.len() as int),
        pos_ok(pos),
        0 <= c < n,
        n <= 256,
        !(q <= stop < q + dsize(d)),
        forall|fa: int, fb: int| #[trigger] walk_s(is, pos[target(d, c) as int] as int, c, fa, fb, f, stop) == Some(r),
        walk0_s(is, pos[target(d, c) as int] as int, c, f, stop) == Some(r),
    ensures
        walk0_s(is, q, c, (f + dsize(d)) as nat, stop) == Some(r),
{
    let l = d.list@;
    let big = (f + dsize(d)) as nat;
    if d.eq {
        lemma_eq_walk(is, q, l, d.common, pos, 0, c, f, stop, r);
        if l.len() > 0 {
            assert(walk0_s(is, q, c, big, stop) == walk_s(is, q, c, 0, 0, big, stop));
        } else {
            let t = pos[d.common as int] as int;
            lemma_rel26(q, t);
            assert(walk0_s(is, q, c, big, stop) == walk0_s(is, t, c, f, stop));
        }
    } else {
        lemma_tree_index(l, c, 0, l.len() as int);
        lemma_tree_walk(is, q, l, pos, 0, l.len() as int, c, f, stop, r);
        if l.len() > 1 {
            assert(walk0_s(is, q, c, big, stop) == walk_s(is, q, c, 0, 0, big, stop));
        } else {
            let t = pos[l[0].1 as int] as int;
            lemma_rel26(q, t);
            assert(walk0_s(is, q, c, big, stop) == walk0_s(is, t, c, f, stop));
        }
    }
}

/// The dispatch `a64` emits over `to` (each class's target, below `m`):
/// by equality when every class but at most [`EQ_CLASSES`] has one target
/// (the first target with the most classes), else the tree over the runs
/// of consecutive classes with one target.
pub(crate) fn plan(to: &Vec<usize>, Ghost(m): Ghost<int>) -> (d: Disp)
    requires
        1 <= to@.len() <= 256,
        forall|c: int| 0 <= c < to@.len() ==> (#[trigger] to@[c] as int) < m,
    ensures
        disp_wf(d, to@.len() as int, m),
        forall|c: int| 0 <= c < to@.len() ==> #[trigger] target(d, c) == to@[c],
        dsize(d) <= 3 * to@.len(),
{
    let n = to.len();
    // The targets and how many classes each has.
    let mut counts: Vec<(usize, usize)> = Vec::with_capacity(n);
    let mut c: usize = 0;
    while c < n
        invariant
            n == to@.len() <= 256,
            c <= n,
            counts@.len() <= c,
            forall|j: int| 0 <= j < counts@.len() ==> (#[trigger] counts@[j]).1 <= c && (counts@[j].0 as int) < m,
            counts@.len() > 0 || c == 0,
            forall|c: int| 0 <= c < to@.len() ==> (#[trigger] to@[c] as int) < m,
        decreases n - c,
    {
        let t = to[c];
        let mut j: usize = 0;
        let mut seen = false;
        while j < counts.len()
            invariant
                n == to@.len() <= 256,
                c < n,
                j <= counts@.len() <= c,
                (t as int) < m,
                seen ==> counts@.len() > 0,
                forall|j: int| 0 <= j < counts@.len() ==> (#[trigger] counts@[j]).1 <= c + 1 && (counts@[j].0 as int) < m,
            decreases counts@.len() - j,
        {
            if counts[j].0 == t {
                let k = counts[j].1;
                counts.set(j, (t, if k <= c { k + 1 } else { k }));
                seen = true;
            }
            j += 1;
        }
        if !seen {
            counts.push((t, 1));
        }
        c += 1;
    }
    let mut common = counts[0].0;
    let mut most = counts[0].1;
    let mut j: usize = 1;
    while j < counts.len()
        invariant
            1 <= j <= counts@.len() || counts@.len() == 0,
            (common as int) < m,
            forall|j: int| 0 <= j < counts@.len() ==> (#[trigger] counts@[j]).1 <= n && (counts@[j].0 as int) < m,
        decreases counts@.len() - j,
    {
        if counts[j].1 > most {
            common = counts[j].0;
            most = counts[j].1;
        }
        j += 1;
    }
    let mut list: Vec<(u8, usize)> = Vec::with_capacity(n);
    if most <= n && n - most <= EQ_CLASSES {
        let mut c: usize = 0;
        while c < n
            invariant
                n == to@.len() <= 256,
                c <= n,
                (common as int) < m,
                list@.len() <= c,
                sorted(list@),
                forall|j: int|
                    0 <= j < list@.len() ==> (#[trigger] list@[j]).0 < c && list@[j].1 == to@[list@[j].0 as int] && list@[j].1
                        != common,
                forall|v: int| 0 <= v < c ==> (#[trigger] to@[v] != common <==> exists|j: int| 0 <= j < list@.len() && list@[j].0 == v),
                forall|c: int| 0 <= c < to@.len() ==> (#[trigger] to@[c] as int) < m,
            decreases n - c,
        {
            let ghost l0 = list@;
            if to[c] != common {
                list.push((c as u8, to[c]));
                assert(list@[l0.len() as int].0 == c);
                assert forall|v: int| 0 <= v <= c implies (#[trigger] to@[v] != common <==> exists|j: int|
                    0 <= j < list@.len() && list@[j].0 == v) by {
                    if v < c {
                        if to@[v] != common {
                            let j = choose|j: int| 0 <= j < l0.len() && l0[j].0 == v;
                            assert(list@[j] == l0[j]);
                        } else {
                            assert forall|j: int| 0 <= j < list@.len() implies list@[j].0 != v by {
                                if j < l0.len() {
                                    assert(list@[j] == l0[j]);
                                }
                            }
                        }
                    } else {
                        assert(list@[l0.len() as int].0 == v);
                    }
                }
            } else {
                assert forall|j: int| 0 <= j < list@.len() implies list@[j].0 != c by {}
            }
            c += 1;
        }
        let d = Disp { eq: true, common, list };
        assert forall|c: int| 0 <= c < to@.len() implies #[trigger] target(d, c) == to@[c] by {
            lemma_eq_index(d.list@, c, 0);
            if to@[c] != common {
                let j = choose|j: int| 0 <= j < d.list@.len() && d.list@[j].0 == c;
                assert(d.list@[j].0 as int == c);
            }
        }
        return d;
    }
    let mut c: usize = 0;
    while c < n
        invariant
            n == to@.len() <= 256,
            c <= n,
            list@.len() <= c,
            c > 0 ==> list@.len() >= 1 && list@[0].0 == 0,
            sorted(list@),
            forall|j: int| 0 <= j < list@.len() ==> (#[trigger] list@[j]).0 < c && list@[j].1 == to@[list@[j].0 as int],
            c > 0 ==> list@[list@.len() - 1].1 == to@[c - 1],
            forall|v: int, j: int| 0 <= v < c && #[trigger] covers(list@, j, v) ==> list@[j].1 == to@[v],
            forall|c: int| 0 <= c < to@.len() ==> (#[trigger] to@[c] as int) < m,
        decreases n - c,
    {
        let ghost l0 = list@;
        if list.len() == 0 || list[list.len() - 1].1 != to[c] {
            list.push((c as u8, to[c]));
            assert forall|v: int, j: int| 0 <= v <= c && #[trigger] covers(list@, j, v) implies list@[j].1 == to@[v] by {
                if j < l0.len() {
                    assert(list@[j] == l0[j]);
                    if j + 1 < l0.len() {
                        assert(list@[j + 1] == l0[j + 1]);
                        assert(covers(l0, j, v));
                    } else {
                        assert(v < c);
                        assert(covers(l0, j, v));
                    }
                }
            }
        } else {
            assert forall|v: int, j: int| 0 <= v <= c && #[trigger] covers(list@, j, v) implies list@[j].1 == to@[v] by {
                if v == c && j + 1 < list@.len() {
                    assert(list@[j + 1].0 < c);
                }
            }
        }
        c += 1;
    }
    let d = Disp { eq: false, common: 0, list };
    assert forall|c: int| 0 <= c < to@.len() implies #[trigger] target(d, c) == to@[c] by {
        lemma_tree_index(d.list@, c, 0, d.list@.len() as int);
    }
    d
}

/// The first entry naming `c` from `j`, when one does.
proof fn lemma_eq_index(l: Seq<(u8, usize)>, c: int, j: int)
    requires
        0 <= j <= l.len(),
    ensures
        j <= eq_index(l, c, j) <= l.len(),
        eq_index(l, c, j) < l.len() ==> l[eq_index(l, c, j)].0 as int == c,
        (exists|k: int| j <= k < l.len() && l[k].0 as int == c) ==> eq_index(l, c, j) < l.len(),
    decreases l.len() - j,
{
    if j < l.len() && l[j].0 as int != c {
        lemma_eq_index(l, c, j + 1);
        if exists|k: int| j <= k < l.len() && l[k].0 as int == c {
            let k = choose|k: int| j <= k < l.len() && l[k].0 as int == c;
            assert(k != j);
        }
    }
}

/// The words of a planned dispatch.
pub(crate) fn size(d: &Disp) -> (r: usize)
    requires
        d.list@.len() <= 256,
    ensures
        r as int == dsize(*d),
{
    if d.eq {
        2 * d.list.len() + 1
    } else if d.list.len() == 0 {
        0
    } else {
        3 * d.list.len() - 2
    }
}

/// The tree over runs `lo..hi` of `l`, at the end of `is`.
fn emit_tree(is: &mut Ops, l: &Vec<(u8, usize)>, pos: &Vec<usize>, lo: usize, hi: usize, Ghost(p): Ghost<Program>)
    requires
        0 <= lo < hi <= l@.len() <= 256,
        forall|j: int| 0 <= j < l@.len() ==> (#[trigger] l@[j]).1 < pos@.len() && class_index(p, l@[j].0 as int),
        pos_ok(pos@),
        old(is)@.len() + tsize(hi - lo) <= 0x7C00,
        all_ok(old(is)@, p),
        old(is).low(),
    ensures
        final(is)@.len() == old(is)@.len() + tsize(hi - lo),
        prefix(old(is)@, final(is)@),
        tree_at(final(is)@, old(is)@.len() as int, l@, pos@, lo as int, hi as int),
        all_ok(final(is)@, p),
        final(is).low(),
    decreases hi - lo,
{
    let q = is.len();
    let ghost i0 = is@;
    if hi - lo <= 1 {
        let t = pos[l[lo].1];
        proof {
            lemma_rel26(q as int, t as int);
        }
        put(is, Op::Jump { imm: rel26_exec(q, t) }, Ghost(p));
        return;
    }
    let mid = lo + (hi - lo) / 2;
    let right = q + 2 + (3 * (mid - lo) - 2);
    proof {
        lemma_rel19(q + 1, right as int);
    }
    put(is, Op::CmpWImm { n: 9, imm: l[mid].0 as u32 }, Ghost(p));
    let ghost ia = is@;
    put(is, Op::Br { cond: Cond::Hs, imm: rel19_exec(q + 1, right) }, Ghost(p));
    let ghost i1 = is@;
    proof {
        lemma_prefix_trans(i0, ia, i1);
    }
    emit_tree(is, l, pos, lo, mid, Ghost(p));
    let ghost i2 = is@;
    emit_tree(is, l, pos, mid, hi, Ghost(p));
    proof {
        lemma_tree_ext(i2, is@, q + 2, l@, pos@, lo as int, mid as int);
        lemma_prefix_trans(i1, i2, is@);
        lemma_prefix_trans(i0, i1, is@);
        lemma_prefix_at(i1, is@, q as int);
        lemma_prefix_at(i1, is@, q + 1);
    }
}

/// `d`, with its targets at `pos`, at the end of `is`.
// `q` is read by the proof, which a plain build erases.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
pub(crate) fn emit(is: &mut Ops, d: &Disp, pos: &Vec<usize>, Ghost(p): Ghost<Program>, Ghost(n): Ghost<int>)
    requires
        disp_wf(*d, n, pos@.len() as int),
        n <= 256,
        forall|j: int| 0 <= j < d.list@.len() ==> class_index(p, (#[trigger] d.list@[j]).0 as int),
        pos_ok(pos@),
        old(is)@.len() + dsize(*d) <= 0x7C00,
        all_ok(old(is)@, p),
        old(is).low(),
    ensures
        final(is)@.len() == old(is)@.len() + dsize(*d),
        prefix(old(is)@, final(is)@),
        disp_at(final(is)@, old(is)@.len() as int, *d, pos@),
        all_ok(final(is)@, p),
        final(is).low(),
{
    let q = is.len();
    let ghost i0 = is@;
    if !d.eq {
        emit_tree(is, &d.list, pos, 0, d.list.len(), Ghost(p));
        return;
    }
    proof {
        lemma_prefix_refl(i0);
    }
    let mut j: usize = 0;
    while j < d.list.len()
        invariant
            j <= d.list@.len() <= 256,
            disp_wf(*d, n, pos@.len() as int),
            pos_ok(pos@),
            forall|j: int| 0 <= j < d.list@.len() ==> class_index(p, (#[trigger] d.list@[j]).0 as int),
            q == i0.len(),
            q + dsize(*d) <= 0x7C00,
            is@.len() == q + 2 * j,
            prefix(i0, is@),
            all_ok(is@, p),
            is.low(),
            forall|k: int|
                0 <= k < j ==> is@[q + 2 * k] == (Insn::CmpImm { n: 9, imm: (#[trigger] d.list@[k]).0 as u32 }) && is@[q + 2 * k
                    + 1] == (Insn::BCond { cond: Cond::Eq, imm: rel19(q + 2 * k + 1, pos@[d.list@[k].1 as int] as int) }),
        decreases d.list@.len() - j,
    {
        let (c, t) = d.list[j];
        let at = is.len();
        let ghost i1 = is@;
        proof {
            lemma_rel19(at + 1, pos@[t as int] as int);
        }
        put(is, Op::CmpWImm { n: 9, imm: c as u32 }, Ghost(p));
        let ghost ia = is@;
        put(is, Op::Br { cond: Cond::Eq, imm: rel19_exec(at + 1, pos[t]) }, Ghost(p));
        proof {
            lemma_prefix_trans(i1, ia, is@);
            lemma_prefix_trans(i0, i1, is@);
        }
        assert forall|k: int|
            0 <= k <= j implies is@[q + 2 * k] == (Insn::CmpImm { n: 9, imm: (#[trigger] d.list@[k]).0 as u32 }) && is@[q + 2 * k
                + 1] == (Insn::BCond { cond: Cond::Eq, imm: rel19(q + 2 * k + 1, pos@[d.list@[k].1 as int] as int) }) by {
            if k < j {
                assert(is@[q + 2 * k] == i1[q + 2 * k] && is@[q + 2 * k + 1] == i1[q + 2 * k + 1]);
            }
        }
        j += 1;
    }
    let at = is.len();
    proof {
        lemma_rel26(at as int, pos@[d.common as int] as int);
    }
    let ghost i1 = is@;
    put(is, Op::Jump { imm: rel26_exec(at, pos[d.common]) }, Ghost(p));
    proof {
        lemma_prefix_trans(i0, i1, is@);
    }
    assert forall|k: int|
        0 <= k < d.list@.len() implies is@[q + 2 * k] == (Insn::CmpImm { n: 9, imm: (#[trigger] d.list@[k]).0 as u32 }) && is@[q + 2 * k
            + 1] == (Insn::BCond { cond: Cond::Eq, imm: rel19(q + 2 * k + 1, pos@[d.list@[k].1 as int] as int) }) by {
        assert(is@[q + 2 * k] == i1[q + 2 * k] && is@[q + 2 * k + 1] == i1[q + 2 * k + 1]);
    }
}

} // verus!
