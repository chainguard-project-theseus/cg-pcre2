//! The call link (BT-link S2, #2200, docs/jit.md section 3.5): in a
//! layout with recursion (`BtLay::rec`), block word `btsim::blink` past
//! the variables and below the data words keeps the call link. The
//! recursion's templates and the groups' marks load it into x14 before
//! they push a frame, so the frame's aux word carries it, and store it
//! back as the frames are pushed and popped.
//!
//! - [`lemma_link_in`]: the word is in the block, so a load of it reads a
//!   64-bit word.
//! - [`lemma_s_link_str`]: a store of a register into it keeps
//!   [`rel_nl`]: no other word the relation reads moves.
//! - [`link_ok`], the invariant `btnative::rel_core` adds in a layout
//!   with recursion, and its lemmas: the empty stack, a push, a pop, a
//!   cut to a prefix or below a mark, frames kept.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btnative::{blast_ok, fw_l, lemma_blast_keep, rel_core, rel_nl};
#[cfg(verus_keep_ghost)]
use super::btrun::{data_in, lemma_s_frldr, lemma_s_ldr, lemma_s_str, lemma_then, regs_ok};
#[cfg(verus_keep_ghost)]
use super::btsim::{BMem, Bm, BtLay, blink, d0, exec_b, rk};
#[cfg(verus_keep_ghost)]
use super::check::{Insn, Mach, m64};
#[cfg(verus_keep_ghost)]
use super::sim::at_code;
#[cfg(verus_keep_ghost)]
use crate::vm::prog::Program;
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{AttemptView, ChoiceC, rec_open};

verus! {

/// The link's word is in the block, past the call's words and below the
/// data words, and holds a 64-bit word.
pub(crate) proof fn lemma_link_in(c: Bm, mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>, st: Seq<ChoiceC>)
    requires
        rel_nl(c, mem, p, l, v, st),
        l.rec,
    ensures
        super::btenc::V0 <= blink(l) < d0(l),
        blink(l) < c.blk.len(),
        0 <= c.blk[blink(l)] < m64(),
{
    assert(data_in(c.blk, l));
}

/// `str xT, [x3, #8L]` of the link's word ([`blink`]): one step, and
/// [`rel_nl`] kept over the block it leaves.
pub(crate) proof fn lemma_s_link_str(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    st: Seq<ChoiceC>,
    t: u32,
) -> (d: Bm)
    requires
        rel_nl(c, mem, p, l, v, st),
        l.rec,
        0 <= c.m.pc < is.len(),
        is[c.m.pc] == (Insn::StrBlk { t, k: blink(l) as u32 }),
        t < 32,
    ensures
        exec_b(is, c, mem, 1) == Some(d),
        d.m == (Mach { pc: c.m.pc + 1, ..c.m }),
        d.fr == c.fr,
        d.blk == c.blk.update(blink(l), c.m.x[t as int]),
        d.blk.len() == c.blk.len(),
        forall|j: int| 0 <= j < c.blk.len() && j != blink(l) ==> #[trigger] d.blk[j] == c.blk[j],
        rel_nl(d, mem, p, l, v, st),
{
    lemma_link_in(c, mem, p, l, v, st);
    assert(blink(l) < 0x1_0000_0000) by {
        assert(super::btsim::nv(l) <= super::btenc::MAX_VARS);
    }
    let k = blink(l) as u32;
    assert(k as int == blink(l));
    lemma_s_str(is, c, mem, t, k);
    let d = exec_b(is, c, mem, 1)->0;
    let x = c.m.x[t as int];
    assert(0 <= x < m64());
    assert(d.blk == c.blk.update(blink(l), x));
    lemma_link_set(c, d, mem, p, l, v, st, x);
    d
}

/// A block whose link's word alone moved, to any 64-bit word, keeps
/// [`rel_nl`].
pub(crate) proof fn lemma_link_set(c: Bm, d: Bm, mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>, st: Seq<ChoiceC>, x: int)
    requires
        rel_nl(c, mem, p, l, v, st),
        l.rec,
        0 <= x < m64(),
        d.blk == c.blk.update(blink(l), x),
        d.fr == c.fr,
        d.m == c.m || d.m == (Mach { pc: c.m.pc + 1, ..c.m }),
    ensures
        rel_nl(d, mem, p, l, v, st),
        d.blk.len() == c.blk.len(),
        forall|j: int| 0 <= j < c.blk.len() && j != blink(l) ==> #[trigger] d.blk[j] == c.blk[j],
{
    lemma_link_in(c, mem, p, l, v, st);
    assert forall|j: int| 0 <= j < l.data.len() implies #[trigger] d.blk[d0(l) + j] == l.data[j] by {
        assert(c.blk[d0(l) + j] == l.data[j]);
    }
    assert(data_in(d.blk, l));
    assert(super::btrun::call_words(d.blk, v));
    assert(regs_ok(d.m));
    if l.mark {
        assert(super::btsim::blast(l) != blink(l));
        lemma_blast_keep(c.blk, d.blk, l, mem.last);
        assert(blast_ok(d.blk, l, mem.last));
    }
    assert(super::btnative::stack_enc(d.fr, p, l, st));
}

/// `btsim::lk_ld` at `c`, before a group's mark's push: in a recursion
/// layout one step, x14 the link; none otherwise. [`rel_core`] kept.
pub(crate) proof fn lemma_lk_ld(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    st: Seq<ChoiceC>,
) -> (r: (nat, Bm))
    requires
        rel_core(c, mem, p, l, v, st),
        0 <= c.m.pc,
        at_code(is, c.m.pc, super::btsim::lk_ld(l)),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.0 == rk(l),
        r.1.m == (Mach { x: r.1.m.x, pc: c.m.pc + rk(l), ..c.m }),
        r.1.blk == c.blk && r.1.fr == c.fr,
        r.1.m.x.len() == c.m.x.len(),
        forall|x: int| 0 <= x < 32 && x != 14 ==> #[trigger] r.1.m.x[x] == c.m.x[x],
        l.rec ==> r.1.m.x[14] == c.blk[blink(l)],
        rel_core(r.1, mem, p, l, v, st),
        // BT-scs (#2108 item 2): x1 kept (at most one step).
        super::btscs::x1_kept(is, c, mem, r.0),
{
    if l.rec {
        lemma_link_in(c, mem, p, l, v, st);
        assert(is[c.m.pc + 0] == super::btsim::lk_ld(l)[0]);
        assert(is[c.m.pc] == Insn::LdrBlk { t: 14, k: blink(l) as u32 });
        let k = blink(l) as u32;
        assert(k as int == blink(l));
        lemma_s_ldr(is, c, mem, 14, k);
        let d = exec_b(is, c, mem, 1)->0;
        assert(regs_ok(d.m));
        (1, d)
    } else {
        (0, c)
    }
}

/// `btsim::lk_rl` at `d`, an end's scan having left x16 at the mark
/// `st[j]`'s frame: in a recursion layout two steps, the mark's word 2
/// (the link below it, [`link_ok`]) back into the link's word; none
/// otherwise. [`rel_core`] of the stack cut below the mark.
pub(crate) proof fn lemma_lk_rl(
    is: Seq<Insn>,
    d: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    st: Seq<ChoiceC>,
    j: int,
    w: int,
) -> (r: (nat, Bm))
    requires
        rel_nl(d, mem, p, l, v, st.subrange(0, j)),
        l.rec ==> link_ok(w, d.fr, mem.frames, p, l, st),
        0 <= j < st.len(),
        lk_fr(st[j]),
        0 <= d.m.pc,
        at_code(is, d.m.pc, super::btsim::lk_rl(l)),
        fw_l(l) >= 4,
        d.m.x[16] == mem.frames + 8 * (j * fw_l(l)),
        0 <= j * fw_l(l),
        j * fw_l(l) + fw_l(l) <= d.fr.len(),
    ensures
        exec_b(is, d, mem, r.0) == Some(r.1),
        r.0 == 2 * rk(l),
        r.1.m == (Mach { x: r.1.m.x, pc: d.m.pc + 2 * rk(l), ..d.m }),
        r.1.fr == d.fr,
        r.1.m.x.len() == d.m.x.len(),
        forall|x: int| 0 <= x < 32 && x != 11 ==> #[trigger] r.1.m.x[x] == d.m.x[x],
        r.1.blk.len() == d.blk.len(),
        forall|i: int| 0 <= i < d.blk.len() && i != blink(l) ==> #[trigger] r.1.blk[i] == d.blk[i],
        !l.rec ==> r.1 == d,
        rel_core(r.1, mem, p, l, v, st.subrange(0, j)),
{
    let cut = st.subrange(0, j);
    if l.rec {
        let b = j * fw_l(l);
        lemma_link_cut(w, d.fr, mem.frames, p, l, st, j);
        assert(0 <= d.fr[b + 2] < m64());
        assert(is[d.m.pc + 0] == super::btsim::lk_rl(l)[0]);
        assert(is[d.m.pc] == Insn::FrLdr { t: 11, k: 2 });
        assert(is[d.m.pc + 1] == super::btsim::lk_rl(l)[1]);
        assert(is[d.m.pc + 1] == Insn::StrBlk { t: 11, k: blink(l) as u32 });
        lemma_s_frldr(is, d, mem, 11, 2, b);
        let d1 = exec_b(is, d, mem, 1)->0;
        assert(regs_ok(d1.m));
        assert(rel_nl(d1, mem, p, l, v, cut));
        let d2 = lemma_s_link_str(is, d1, mem, p, l, v, cut, 11);
        lemma_then(is, d, d1, d2, mem, 1, 1);
        assert(d2.blk[blink(l)] == d.fr[b + 2]);
        assert(rel_core(d2, mem, p, l, v, cut));
        (2, d2)
    } else {
        (0, d)
    }
}

// ---- The invariant ----

/// The link of the frame `i` over the region at `base`: the end of its
/// frame (x6 just past its push), or 0 for none (`i` below 0). 0 is below
/// the region (at least 0x10000), so one compare tells "none".
pub(crate) open spec fn lnk(base: int, l: BtLay, i: int) -> int {
    if i < 0 {
        0
    } else {
        base + 8 * ((i + 1) * fw_l(l))
    }
}

/// The frames whose aux word (word 2) holds the link at their push: a
/// call's or a return's mark, a group's mark, and a verb's frame
/// (BT-recurse-then, #2423: `btsim::verb_insns` loads the link before its
/// push).
pub(crate) open spec fn lk_fr(ch: ChoiceC) -> bool {
    ch is Rec || ch is Mark || ch is Verb
}

/// The call link's invariant (BT-link S2): the word `w` (the block's
/// [`blink`]) holds the link of the innermost open call of the stack `st`
/// (`spec::rec_open`), and each [`lk_fr`] frame's word 2 the link of the
/// stack below it. Opaque: the step lemmas carry it through
/// `btnative::rel_core` untouched, and the writers keep it with this file's
/// lemmas.
#[verifier::opaque]
pub(crate) open spec fn link_ok(w: int, fr: Seq<int>, base: int, p: Program<u8>, l: BtLay, st: Seq<ChoiceC>) -> bool {
    &&& w == lnk(base, l, rec_open(p, st, 0))
    &&& forall|i: int|
        0 <= i < st.len() && lk_fr(#[trigger] st[i]) ==> fr[i * fw_l(l) + 2] == lnk(base, l, rec_open(p, st.subrange(0, i), 0))
}

/// [`link_ok`]'s word is the link of the innermost open call.
pub(crate) proof fn lemma_link_val(w: int, fr: Seq<int>, base: int, p: Program<u8>, l: BtLay, st: Seq<ChoiceC>)
    requires
        link_ok(w, fr, base, p, l, st),
    ensures
        w == lnk(base, l, rec_open(p, st, 0)),
{
    reveal(link_ok);
}

/// A [`lk_fr`] frame's word 2 is the link of the stack below it.
pub(crate) proof fn lemma_link_fr(w: int, fr: Seq<int>, base: int, p: Program<u8>, l: BtLay, st: Seq<ChoiceC>, i: int)
    requires
        link_ok(w, fr, base, p, l, st),
        0 <= i < st.len(),
        lk_fr(st[i]),
    ensures
        fr[i * fw_l(l) + 2] == lnk(base, l, rec_open(p, st.subrange(0, i), 0)),
{
    reveal(link_ok);
}

/// [`link_ok`] of the empty stack: the word 0.
pub(crate) proof fn lemma_link_empty(fr: Seq<int>, base: int, p: Program<u8>, l: BtLay)
    ensures
        link_ok(0, fr, base, p, l, Seq::<ChoiceC>::empty()),
{
    reveal(link_ok);
}

/// [`link_ok`] over frames that keep the stack's words 2.
pub(crate) proof fn lemma_link_keep(w: int, fr: Seq<int>, fr2: Seq<int>, base: int, p: Program<u8>, l: BtLay, st: Seq<ChoiceC>)
    requires
        link_ok(w, fr, base, p, l, st),
        forall|i: int| 0 <= i < st.len() && lk_fr(st[i]) ==> fr2[i * fw_l(l) + 2] == fr[i * fw_l(l) + 2],
    ensures
        link_ok(w, fr2, base, p, l, st),
{
    reveal(link_ok);
    assert forall|i: int| 0 <= i < st.len() && lk_fr(#[trigger] st[i]) implies fr2[i * fw_l(l) + 2] == lnk(
        base,
        l,
        rec_open(p, st.subrange(0, i), 0),
    ) by {
        assert(fr2[i * fw_l(l) + 2] == fr[i * fw_l(l) + 2]);
    }
}

/// [`link_ok`] of a prefix of the stack, with the prefix's link.
pub(crate) proof fn lemma_link_prefix(w: int, fr: Seq<int>, base: int, p: Program<u8>, l: BtLay, st: Seq<ChoiceC>, j: int, w2: int)
    requires
        link_ok(w, fr, base, p, l, st),
        0 <= j <= st.len(),
        w2 == lnk(base, l, rec_open(p, st.subrange(0, j), 0)),
    ensures
        link_ok(w2, fr, base, p, l, st.subrange(0, j)),
{
    reveal(link_ok);
    let s = st.subrange(0, j);
    assert forall|i: int| 0 <= i < s.len() && lk_fr(#[trigger] s[i]) implies fr[i * fw_l(l) + 2] == lnk(
        base,
        l,
        rec_open(p, s.subrange(0, i), 0),
    ) by {
        assert(s[i] == st[i]);
        assert(s.subrange(0, i) =~= st.subrange(0, i));
    }
}

/// [`link_ok`] of the stack cut below its [`lk_fr`] frame `j`: the word
/// that frame's word 2.
pub(crate) proof fn lemma_link_cut(w: int, fr: Seq<int>, base: int, p: Program<u8>, l: BtLay, st: Seq<ChoiceC>, j: int)
    requires
        link_ok(w, fr, base, p, l, st),
        0 <= j < st.len(),
        lk_fr(st[j]),
    ensures
        link_ok(fr[j * fw_l(l) + 2], fr, base, p, l, st.subrange(0, j)),
{
    lemma_link_fr(w, fr, base, p, l, st, j);
    lemma_link_prefix(w, fr, base, p, l, st, j, fr[j * fw_l(l) + 2]);
}

/// [`link_ok`] of the stack popped: a call's or a return's mark gives its
/// word 2 back, any other frame leaves the word.
pub(crate) proof fn lemma_link_pop(w: int, fr: Seq<int>, base: int, p: Program<u8>, l: BtLay, st: Seq<ChoiceC>)
    requires
        link_ok(w, fr, base, p, l, st),
        st.len() > 0,
    ensures
        st.last() is Rec ==> link_ok(fr[(st.len() - 1) * fw_l(l) + 2], fr, base, p, l, st.drop_last()),
        !(st.last() is Rec) ==> link_ok(w, fr, base, p, l, st.drop_last()),
{
    let n = st.len() - 1;
    assert(st.subrange(0, n) =~= st.drop_last());
    assert(st.last() == st[n]);
    if st.last() is Rec {
        lemma_link_cut(w, fr, base, p, l, st, n);
    } else {
        lemma_link_val(w, fr, base, p, l, st);
        assert(rec_open(p, st, 0) == rec_open(p, st.drop_last(), 0));
        lemma_link_prefix(w, fr, base, p, l, st, n, w);
    }
}

/// [`link_ok`] of the stack pushed with `ch`, over frames that keep the
/// stack's words and, for a [`lk_fr`] frame, hold the old word in its
/// word 2: with the push's link, the old one's for a frame that is not a
/// recursion's, the frame's own for a call's.
pub(crate) proof fn lemma_link_push(
    w: int,
    fr: Seq<int>,
    fr2: Seq<int>,
    base: int,
    p: Program<u8>,
    l: BtLay,
    st: Seq<ChoiceC>,
    ch: ChoiceC,
)
    requires
        link_ok(w, fr, base, p, l, st),
        forall|i: int| 0 <= i < st.len() && lk_fr(st[i]) ==> fr2[i * fw_l(l) + 2] == fr[i * fw_l(l) + 2],
        lk_fr(ch) ==> fr2[st.len() * fw_l(l) + 2] == w,
    ensures
        link_ok(lnk(base, l, rec_open(p, st.push(ch), 0)), fr2, base, p, l, st.push(ch)),
        !(ch is Rec) ==> rec_open(p, st.push(ch), 0) == rec_open(p, st, 0),
        ch matches ChoiceC::Rec(x) && crate::vm::spec::calls_c(p, x) ==> rec_open(p, st.push(ch), 0) == st.len(),
{
    reveal(link_ok);
    let s2 = st.push(ch);
    assert(s2.drop_last() =~= st);
    assert(s2.last() == ch);
    assert forall|i: int| 0 <= i < s2.len() && lk_fr(#[trigger] s2[i]) implies fr2[i * fw_l(l) + 2] == lnk(
        base,
        l,
        rec_open(p, s2.subrange(0, i), 0),
    ) by {
        if i < st.len() {
            assert(s2[i] == st[i]);
            assert(s2.subrange(0, i) =~= st.subrange(0, i));
            assert(fr2[i * fw_l(l) + 2] == fr[i * fw_l(l) + 2]);
        } else {
            assert(s2.subrange(0, i) =~= st);
        }
    }
}

/// The stack cut above its [`lk_fr`] frame `j`, that frame kept
/// (BT-recurse-then, #2423: a scoped `(*THEN)`'s resume): the link the
/// stack below the frame has, which is the frame's word 2.
pub(crate) proof fn lemma_link_keep_top(
    w: int,
    w2: int,
    fr: Seq<int>,
    base: int,
    p: Program<u8>,
    l: BtLay,
    st: Seq<ChoiceC>,
    j: int,
)
    requires
        link_ok(w, fr, base, p, l, st),
        link_ok(w2, fr, base, p, l, st.subrange(0, j)),
        0 <= j < st.len(),
        lk_fr(st[j]),
        !(st[j] is Rec),
    ensures
        link_ok(w2, fr, base, p, l, st.subrange(0, j + 1)),
{
    let low = st.subrange(0, j);
    let cut = st.subrange(0, j + 1);
    assert(low.push(st[j]) =~= cut);
    lemma_link_val(w2, fr, base, p, l, low);
    lemma_link_fr(w, fr, base, p, l, st, j);
    lemma_link_push(w2, fr, fr, base, p, l, low, st[j]);
}

/// A return's push (BT-recurse's `GroupEnd`): the link is the open call's
/// frame's word 2 (`spec::lemma_rec_open_ret`).
pub(crate) proof fn lemma_link_ret(w: int, fr: Seq<int>, base: int, p: Program<u8>, l: BtLay, st: Seq<ChoiceC>, ch: ChoiceC)
    requires
        link_ok(w, fr, base, p, l, st),
        rec_open(p, st, 0) >= 0,
        ch matches ChoiceC::Rec(x) && !crate::vm::spec::calls_c(p, x),
    ensures
        fr[rec_open(p, st, 0) * fw_l(l) + 2] == lnk(base, l, rec_open(p, st.push(ch), 0)),
{
    let c = rec_open(p, st, 0);
    let s2 = st.push(ch);
    assert(s2.drop_last() =~= st);
    assert(s2.last() == ch);
    crate::vm::spec::lemma_rec_open(p, st, 0);
    crate::vm::spec::lemma_rec_open_ret(p, st, 0);
    lemma_link_fr(w, fr, base, p, l, st, c);
}

/// A push of a frame that is no recursion's mark over frames that keep
/// the stack's words (a push's `btnative::lemma_push_fr`), a group's mark
/// holding the link in its word 2: the link kept, in a layout with one.
pub(crate) proof fn lemma_link_push_nr(
    w: int,
    fr: Seq<int>,
    fr2: Seq<int>,
    base: int,
    p: Program<u8>,
    l: BtLay,
    st: Seq<ChoiceC>,
    ch: ChoiceC,
)
    requires
        l.rec ==> link_ok(w, fr, base, p, l, st),
        fw_l(l) >= 4,
        forall|i: int| 0 <= i < st.len() * fw_l(l) ==> #[trigger] fr2[i] == fr[i],
        !(ch is Rec),
        l.rec && lk_fr(ch) ==> fr2[st.len() * fw_l(l) + 2] == w,
    ensures
        l.rec ==> link_ok(w, fr2, base, p, l, st.push(ch)),
{
    if l.rec {
        lemma_link_val(w, fr, base, p, l, st);
        let fw = fw_l(l);
        assert forall|i: int| 0 <= i < st.len() && lk_fr(st[i]) implies fr2[i * fw_l(l) + 2] == fr[i * fw_l(l) + 2] by {
            assert(0 <= i * fw + 2 < st.len() * fw) by (nonlinear_arith)
                requires
                    0 <= i < st.len(),
                    fw >= 4,
            ;
        }
        lemma_link_push(w, fr, fr2, base, p, l, st, ch);
    }
}

/// A cut to the innermost open call's mark, kept (`btsim::vrec_insns`,
/// `btsim::acc_rec_insns`): the link kept.
pub(crate) proof fn lemma_link_open(w: int, fr: Seq<int>, base: int, p: Program<u8>, l: BtLay, st: Seq<ChoiceC>)
    requires
        link_ok(w, fr, base, p, l, st),
        rec_open(p, st, 0) >= 0,
    ensures
        link_ok(w, fr, base, p, l, st.subrange(0, rec_open(p, st, 0) + 1)),
{
    let c = rec_open(p, st, 0);
    crate::vm::spec::lemma_rec_open(p, st, 0);
    let s = st.subrange(0, c + 1);
    assert(s.last() == st[c]);
    assert(rec_open(p, s, 0) == c);
    lemma_link_val(w, fr, base, p, l, st);
    lemma_link_prefix(w, fr, base, p, l, st, c + 1, w);
}

/// A layout with BT-napl's or BT-scs's frames has no recursion
/// (`spec_napl::napl_prog`, `spec_scs::scs_prog`), so no link.
pub(crate) proof fn lemma_rec_excl(is: Seq<Insn>, p: Program<u8>, l: BtLay)
    requires
        super::btsim::bt_code(is, p, l),
    ensures
        l.napl ==> !l.rec,
        l.scs ==> !l.rec,
{
    assert(super::btsim::bt_code_u(is, p, l));
    assert(l.rec == !crate::vm::spec::no_recurse(p));
    reveal(crate::vm::spec_scs::scs_prog);
    reveal(crate::vm::spec_napl::napl_prog);
    if l.scs {
        assert(super::btscs::scs_adm(p, l));
        reveal(super::btscs::scs_adm);
        assert(crate::vm::spec_scs::scs_prog(p));
        assert(crate::vm::spec::no_recurse(p));
    }
    if l.napl && !l.scs {
        assert(crate::vm::spec_napl::napl_prog(p));
        assert(crate::vm::spec::no_recurse(p));
    }
}

/// The empty stack after a drain with no open call: the link 0, kept.
pub(crate) proof fn lemma_link_drain(w: int, fr: Seq<int>, fr2: Seq<int>, base: int, p: Program<u8>, l: BtLay, st: Seq<ChoiceC>)
    requires
        link_ok(w, fr, base, p, l, st),
        rec_open(p, st, 0) == -1,
    ensures
        w == 0,
        link_ok(w, fr2, base, p, l, Seq::<ChoiceC>::empty()),
{
    lemma_link_val(w, fr, base, p, l, st);
    lemma_link_empty(fr2, base, p, l);
}

} // verus!
