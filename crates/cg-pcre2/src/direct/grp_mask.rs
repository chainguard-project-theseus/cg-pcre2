//! The grouped direct emit's possessive mask, read off its program when the
//! pattern tiers up (verus/theorems/DE1.md, item 23). The emit compiles
//! each repeated piece to one `RepeatOne` whose mode is the piece's greed
//! and no other element to a `RepeatOne`, so the modes of the program's
//! `RepeatOne`s in order are its repeated pieces' ([`lemma_gprog_modes`]),
//! and [`mask_of`] reads the mask ([`gmask_is`]) from them. The compile
//! itself keeps no mask, so a pattern that never tiers up pays nothing.

#[cfg(verus_keep_ghost)]
use super::grp::{gmask_is, gmask_toks};
#[cfg(verus_keep_ghost)]
use super::{bit, rep_poss, reps_before};
#[cfg(verus_keep_ghost)]
use crate::compile::gseq::{ecode, gcode, gprog, lit_start, pchar, wrap};
use crate::vm::{Inst, RepeatMode};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::subset::{GTok, Tok};
use vstd::prelude::*;

verus! {

/// Whether each `RepeatOne` of `s`, in order, is possessive.
pub(super) open spec fn rmodes(s: Seq<Inst>) -> Seq<bool>
    decreases s.len(),
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        rmodes(s.drop_last()) + match s.last() {
            Inst::RepeatOne { mode, .. } => seq![mode is Possessive],
            _ => Seq::empty(),
        }
    }
}

/// Whether each repeat among the first `t` of `ts`, in order, is
/// possessive ([`rep_poss`]).
pub(super) open spec fn tmodes(ts: Seq<Tok>, t: int) -> Seq<bool>
    decreases t,
{
    if t <= 0 {
        Seq::empty()
    } else {
        tmodes(ts, t - 1) + if ts[t - 1] is Rep {
            seq![rep_poss(ts[t - 1])]
        } else {
            Seq::empty()
        }
    }
}

/// The `RepeatOne`s of two runs of code are the first's, then the
/// second's.
proof fn lemma_rmodes_cat(a: Seq<Inst>, b: Seq<Inst>)
    ensures
        rmodes(a + b) == rmodes(a) + rmodes(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(rmodes(b) =~= Seq::<bool>::empty());
        assert(rmodes(a) + rmodes(b) =~= rmodes(a));
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_rmodes_cat(a, b.drop_last());
        assert(rmodes(a + b) =~= rmodes(a) + rmodes(b));
    }
}

/// One instruction's `RepeatOne`s: its own mode, if it is one.
proof fn lemma_rmodes_one(x: Inst)
    ensures
        rmodes(seq![x]) == match x {
            Inst::RepeatOne { mode, .. } => seq![mode is Possessive],
            _ => Seq::<bool>::empty(),
        },
{
    let e = Seq::<Inst>::empty();
    let tail = match x {
        Inst::RepeatOne { mode, .. } => seq![mode is Possessive],
        _ => Seq::<bool>::empty(),
    };
    assert(seq![x].drop_last() =~= e);
    assert(seq![x].last() == x);
    assert(rmodes(e) == Seq::<bool>::empty());
    assert(rmodes(seq![x]) == rmodes(e) + tail);
    assert(Seq::<bool>::empty() + tail =~= tail);
}

/// Two instructions' `RepeatOne`s.
proof fn lemma_rmodes_two(x: Inst, y: Inst)
    ensures
        rmodes(seq![x, y]) == rmodes(seq![x]) + rmodes(seq![y]),
{
    assert(seq![x, y] =~= seq![x] + seq![y]);
    lemma_rmodes_cat(seq![x], seq![y]);
}

/// There are as many modes as repeats ([`reps_before`]).
proof fn lemma_tmodes_len(ts: Seq<Tok>, t: int)
    requires
        0 <= t,
    ensures
        tmodes(ts, t).len() == reps_before(ts, t),
    decreases t,
{
    if t > 0 {
        lemma_tmodes_len(ts, t - 1);
    }
}

/// A repeat's mode is the one at its rank among the repeats.
proof fn lemma_tmodes_at(ts: Seq<Tok>, t: int, k: int)
    requires
        0 <= k < t,
        ts[k] is Rep,
    ensures
        0 <= reps_before(ts, k) < tmodes(ts, t).len(),
        tmodes(ts, t)[reps_before(ts, k)] == rep_poss(ts[k]),
    decreases t,
{
    super::lemma_reps_nonneg(ts, k);
    lemma_tmodes_len(ts, t - 1);
    if k == t - 1 {
        lemma_tmodes_len(ts, k);
    } else {
        lemma_tmodes_at(ts, t - 1, k);
    }
}

/// An element's code has one `RepeatOne`, its greed's, when the element
/// is a repeated piece, and none otherwise.
proof fn lemma_ecode_modes(es: Seq<GTok>, i: int)
    requires
        0 <= i < es.len(),
    ensures
        rmodes(ecode(es, i)) == if gmask_toks(es)[i] is Rep {
            seq![rep_poss(gmask_toks(es)[i])]
        } else {
            Seq::<bool>::empty()
        },
{
    let e = ecode(es, i);
    match es[i] {
        GTok::A(a) => {
            lemma_rmodes_one(e[0]);
            assert(e =~= seq![e[0]]);
        },
        GTok::P(t) => {
            if pchar(es, i - 1) && t is Char {
                assert(e =~= Seq::<Inst>::empty());
                assert(rmodes(e) =~= Seq::<bool>::empty());
            } else if lit_start(es, i) {
                lemma_rmodes_one(e[0]);
                assert(e =~= seq![e[0]]);
            } else {
                match t {
                    Tok::Rep(_, _, _, _) => {
                        lemma_rmodes_two(e[0], e[1]);
                        lemma_rmodes_one(e[0]);
                        lemma_rmodes_one(e[1]);
                        assert(e =~= seq![e[0], e[1]]);
                        assert(rmodes(e) =~= seq![rep_poss(t)]);
                    },
                    _ => {
                        lemma_rmodes_one(e[0]);
                        assert(e =~= seq![e[0]]);
                    },
                }
            }
        },
        GTok::Open(_) => {
            if e.len() == 3 {
                assert(e =~= seq![e[0], e[1]] + seq![e[2]]);
                lemma_rmodes_cat(seq![e[0], e[1]], seq![e[2]]);
                lemma_rmodes_two(e[0], e[1]);
                lemma_rmodes_one(e[0]);
                lemma_rmodes_one(e[1]);
                lemma_rmodes_one(e[2]);
            } else if e.len() == 2 {
                lemma_rmodes_two(e[0], e[1]);
                lemma_rmodes_one(e[0]);
                lemma_rmodes_one(e[1]);
                assert(e =~= seq![e[0], e[1]]);
            } else if e.len() == 1 {
                lemma_rmodes_one(e[0]);
                assert(e =~= seq![e[0]]);
            } else {
                assert(e =~= Seq::<Inst>::empty());
                assert(rmodes(e) =~= Seq::<bool>::empty());
            }
        },
        GTok::Bar => {
            if e.len() == 2 {
                lemma_rmodes_two(e[0], e[1]);
                lemma_rmodes_one(e[0]);
                lemma_rmodes_one(e[1]);
                assert(e =~= seq![e[0], e[1]]);
            } else {
                lemma_rmodes_one(e[0]);
                assert(e =~= seq![e[0]]);
            }
        },
        GTok::Close(_) => {
            if e.len() == 1 {
                lemma_rmodes_one(e[0]);
                assert(e =~= seq![e[0]]);
            } else {
                assert(e =~= Seq::<Inst>::empty());
                assert(rmodes(e) =~= Seq::<bool>::empty());
            }
        },
    }
}

/// The code of the first `n` elements has their repeated pieces' modes,
/// in order.
proof fn lemma_gcode_modes(es: Seq<GTok>, n: int)
    requires
        0 <= n <= es.len(),
    ensures
        rmodes(gcode(es, n)) == tmodes(gmask_toks(es), n),
    decreases n,
{
    if n == 0 {
        assert(rmodes(gcode(es, 0)) =~= Seq::<bool>::empty());
    } else {
        lemma_gcode_modes(es, n - 1);
        lemma_rmodes_cat(gcode(es, n - 1), ecode(es, n - 1));
        lemma_ecode_modes(es, n - 1);
        assert(rmodes(gcode(es, n)) =~= tmodes(gmask_toks(es), n));
    }
}

/// The outer group's `(` and `)` are no repeats: the wrapped elements'
/// modes up to `t + 1` are the elements' up to `t`.
proof fn lemma_wrap_modes(ps: Seq<GTok>, t: int)
    requires
        0 <= t <= ps.len(),
    ensures
        tmodes(gmask_toks(wrap(ps)), t + 1) == tmodes(gmask_toks(ps), t),
    decreases t,
{
    let w = gmask_toks(wrap(ps));
    if t == 0 {
        assert(wrap(ps)[0] == GTok::Open(false));
        assert(!(w[0] is Rep));
        assert(tmodes(w, 0) == Seq::<bool>::empty());
        assert(tmodes(w, 1) == tmodes(w, 0) + Seq::<bool>::empty());
        assert(tmodes(w, 1) =~= Seq::<bool>::empty());
        assert(tmodes(gmask_toks(ps), 0) == Seq::<bool>::empty());
    } else {
        lemma_wrap_modes(ps, t - 1);
        assert(wrap(ps)[t] == ps[t - 1]);
        assert(w[t] == gmask_toks(ps)[t - 1]);
    }
}

/// The modes of the program of the elements `ps` ([`gprog`]) are their
/// repeated pieces'.
proof fn lemma_gprog_modes(ps: Seq<GTok>)
    ensures
        rmodes(gprog(ps)) == tmodes(gmask_toks(ps), ps.len() as int),
{
    let w = wrap(ps);
    let n = w.len() as int;
    lemma_gcode_modes(w, n);
    assert(gprog(ps) =~= gcode(w, n) + seq![Inst::Match]);
    lemma_rmodes_cat(gcode(w, n), seq![Inst::Match]);
    lemma_rmodes_one(Inst::Match);
    lemma_wrap_modes(ps, ps.len() as int);
    let wt = gmask_toks(w);
    assert(!(wt[n - 1] is Rep));
    assert(tmodes(wt, n) =~= tmodes(wt, n - 1));
    assert(rmodes(gprog(ps)) =~= tmodes(gmask_toks(ps), ps.len() as int));
}

/// The grouped direct emit's possessive mask, read off its program `insts`:
/// bit `i` whether its `i`th `RepeatOne` is possessive, with their number,
/// or `None` past 64. For the program the emit makes of the elements `ps`
/// ([`gprog`], as [`super::grp::gprogram`] states), that is the mask of
/// `ps` ([`gmask_is`]).
pub(crate) fn mask_of(insts: &[Inst]) -> (r: super::Mask)
    ensures
        forall|ps: Seq<GTok>| insts@ == gprog(ps) ==> #[trigger] gmask_is(ps, r),
{
    let mut m: u64 = 0;
    let mut n: u32 = 0;
    let mut x: usize = 0;
    proof {
        assert forall|b: int| 0 <= b < 64 implies !bit(m, b) by {
            super::lemma_bit_zero(b as u64);
        }
        assert(insts@.take(0) =~= Seq::<Inst>::empty());
    }
    while x < insts.len()
        invariant
            x <= insts@.len(),
            n <= 64,
            n as int == rmodes(insts@.take(x as int)).len(),
            forall|b: int| 0 <= b < n ==> bit(m, b) == rmodes(insts@.take(x as int))[b],
            forall|b: int| n <= b < 64 ==> !bit(m, b),
        decreases insts@.len() - x,
    {
        let ghost s = insts@.take(x as int + 1);
        proof {
            assert(s.drop_last() =~= insts@.take(x as int));
            assert(s.last() == insts@[x as int]);
        }
        if let Inst::RepeatOne { mode, .. } = &insts[x] {
            if n == 64 {
                return None;
            }
            let ghost m0 = m;
            if matches!(mode, RepeatMode::Possessive) {
                m |= 1u64 << n;
            }
            proof {
                assert forall|b: int| 0 <= b < 64 implies bit(m, b) == if b == n {
                    *mode is Possessive
                } else {
                    bit(m0, b)
                } by {
                    if *mode is Possessive {
                        super::lemma_bit_set(m0, n as u64, b as u64);
                    }
                }
            }
            n += 1;
        }
        x += 1;
    }
    proof {
        assert(insts@.take(insts@.len() as int) =~= insts@);
        assert forall|ps: Seq<GTok>| insts@ == gprog(ps) implies #[trigger] gmask_is(ps, Some((m, n))) by {
            let tt = gmask_toks(ps);
            lemma_gprog_modes(ps);
            lemma_tmodes_len(tt, ps.len() as int);
            assert forall|k: int| 0 <= k < tt.len() && #[trigger] tt[k] is Rep implies reps_before(tt, k) < 64 && bit(
                m,
                reps_before(tt, k),
            ) == rep_poss(tt[k]) by {
                lemma_tmodes_at(tt, tt.len() as int, k);
            }
        }
    }
    Some((m, n))
}

} // verus!
