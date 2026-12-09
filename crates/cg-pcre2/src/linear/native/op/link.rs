//! The emitters' operations, read back from their code, and their branch
//! fields relinked from words to operations.
//!
//! The emitters build their code a slot a word (`op::Ops`): a vector
//! operation of more than one word fills its words' slots, the first with
//! the operation. [`gops`] reads the slots back as operations, each such
//! vector operation one, and their code is the emitters' code ([`codes`]:
//! each operation's words, [`a64s`], at its [`pos`]).
//!
//! The emitters place every branch in words, as the machine counts them.
//! [`relink`] gives each branch the offset in operations to the operation
//! that starts at its word target ([`oat`]). That is the same branch when
//! every target is an operation's first word: under the flags rule as the
//! emitters prove it of their code (`op::aflags_ok`), a branch goes to a
//! [`land`](super::land), which is none of a vector operation's later
//! words ([`lemma_first`]). [`lemma_relink`] proves the relinked
//! operations [`nwf_code`], their placed code the emitters' code and the
//! flags rule ([`nflags_ok`]) of them: the premises of `op::lin`'s and
//! `op::bt`'s theorems.
//!
//! Nothing here is trusted or executable.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::btcheck::{Facts as BtFacts, Shape, cert_bt, succ_bt};
#[cfg(verus_keep_ghost)]
use super::super::check::{Facts, Insn, cert, is_cond, simm, succ_ok, target, wf, wf_bt};
#[cfg(verus_keep_ghost)]
use super::{
    Op, a64, a64_at, a64_inner, a64_placed, a64s, aflag_at, aflags_ok, alen, dfits, fld, lands,
    lemma_a64_ats, lemma_a64_lift, lemma_a64s, lemma_a64s_inner, lemma_alen, lemma_fld_simm,
    lemma_lift_a64, lemma_lift_one, lemma_nwf, lemma_placed_word, lemma_pos, lemma_pos_in,
    lemma_pos_mono, lemma_simm_fits, lemma_simm_fld, lift, multi, nbranch, nfits, nflags_ok, nsets,
    ntarget, nwf, nwf_code, pos, vslots, wlen,
};

verus! {

/// `is` is the code of `os`, branch fields as they are: operation `q`'s
/// words ([`a64s`]) are `is`'s from its [`pos`], and `is` ends with the
/// last operation's.
pub open spec fn codes(os: Seq<Op>, is: Seq<Insn>) -> bool {
    &&& wlen(os) == is.len()
    &&& forall|q: int, j: int|
        0 <= q < os.len() && 0 <= j < alen(os[q]) ==> #[trigger] is[pos(os, q) + j] == #[trigger] a64s(os[q])[j]
}

// ---------------------------------------------------------------------
// Reading the slots back.

/// The slots of `s` from `i` are a vector operation's words: `s[i]` is
/// [`multi`], and the slots after it, to its [`alen`], lower to its later
/// words.
pub open spec fn grp(s: Seq<Op>, i: int) -> bool {
    &&& 0 <= i
    &&& multi(s[i])
    &&& i + alen(s[i]) <= s.len()
    &&& forall|j: int| 1 <= j < alen(s[i]) ==> a64(#[trigger] s[i + j]) == a64s(s[i])[j]
}

/// The words of the last operation of the first `n` slots: a vector
/// operation's whose words end there, else one.
pub open spec fn glast(s: Seq<Op>, n: int) -> int {
    if n >= 3 && grp(s, n - 3) && alen(s[n - 3]) == 3 {
        3
    } else if n >= 2 && grp(s, n - 2) && alen(s[n - 2]) == 2 {
        2
    } else {
        1
    }
}

/// The last operation of the first `n` slots: the vector operation whose
/// words end there, else the last slot's word's [`lift`].
pub open spec fn gop(s: Seq<Op>, n: int) -> Op {
    if glast(s, n) > 1 {
        s[n - glast(s, n)]
    } else {
        lift(a64(s[n - 1]))
    }
}

/// The operations of the first `n` slots of `s`.
pub open spec fn gops(s: Seq<Op>, n: int) -> Seq<Op>
    decreases (if n > 0 {
        n
    } else {
        0
    }),
{
    if n <= 0 {
        Seq::empty()
    } else {
        gops(s, n - glast(s, n)).push(gop(s, n))
    }
}

/// No vector operation's words run past the last slot of `s`: a
/// [`multi`] slot among the last two has all its words in `s`.
pub open spec fn gend(s: Seq<Op>) -> bool {
    forall|i: int| 0 <= i && s.len() - 2 <= i < s.len() && multi(#[trigger] s[i]) ==> i + alen(s[i]) <= s.len()
}

/// [`grp`] reads the same in `t` and in `s + t` from `s`'s end.
proof fn lemma_grp_shift(s: Seq<Op>, t: Seq<Op>, i: int)
    requires
        0 <= i < t.len(),
    ensures
        grp(s + t, s.len() + i) == grp(t, i),
{
    let u = s + t;
    let n = s.len() as int;
    assert(u[n + i] == t[i]);
    if grp(t, i) {
        assert forall|j: int| 1 <= j < alen(u[n + i]) implies a64(#[trigger] u[n + i + j]) == a64s(u[n + i])[j] by {
            assert(u[n + i + j] == t[i + j]);
            assert(a64(t[i + j]) == a64s(t[i])[j]);
        }
    }
    if grp(u, n + i) {
        assert forall|j: int| 1 <= j < alen(t[i]) implies a64(#[trigger] t[i + j]) == a64s(t[i])[j] by {
            assert(u[n + i + j] == t[i + j]);
            assert(a64(u[n + i + j]) == a64s(u[n + i])[j]);
        }
    }
}

/// [`glast`] and [`gop`] read only the slots before `n`, and a vector
/// operation ending by `n`.
proof fn lemma_glast_ext(s: Seq<Op>, u: Seq<Op>, n: int)
    requires
        1 <= n <= s.len(),
        n <= u.len(),
        forall|i: int| 0 <= i < n ==> #[trigger] s[i] == u[i],
    ensures
        glast(s, n) == glast(u, n),
        gop(s, n) == gop(u, n),
{
    if n >= 3 {
        assert(s[n - 3] == u[n - 3]);
        if alen(s[n - 3]) == 3 {
            if grp(s, n - 3) {
                assert forall|j: int| 1 <= j < alen(u[n - 3]) implies a64(#[trigger] u[n - 3 + j]) == a64s(u[n - 3])[j] by {
                    assert(s[n - 3 + j] == u[n - 3 + j]);
                }
            }
            if grp(u, n - 3) {
                assert forall|j: int| 1 <= j < alen(s[n - 3]) implies a64(#[trigger] s[n - 3 + j]) == a64s(s[n - 3])[j] by {
                    assert(s[n - 3 + j] == u[n - 3 + j]);
                }
            }
        }
    }
    if n >= 2 {
        assert(s[n - 2] == u[n - 2]);
        if alen(s[n - 2]) == 2 {
            if grp(s, n - 2) {
                assert forall|j: int| 1 <= j < alen(u[n - 2]) implies a64(#[trigger] u[n - 2 + j]) == a64s(u[n - 2])[j] by {
                    assert(s[n - 2 + j] == u[n - 2 + j]);
                }
            }
            if grp(u, n - 2) {
                assert forall|j: int| 1 <= j < alen(s[n - 2]) implies a64(#[trigger] s[n - 2 + j]) == a64s(s[n - 2])[j] by {
                    assert(s[n - 2 + j] == u[n - 2 + j]);
                }
            }
        }
    }
    assert(s[n - 1] == u[n - 1]);
    if glast(s, n) > 1 {
        assert(s[n - glast(s, n)] == u[n - glast(s, n)]);
    }
}

/// The operations of the first `n` slots are the same in any slots that
/// start with them.
proof fn lemma_gops_ext(s: Seq<Op>, u: Seq<Op>, n: int)
    requires
        0 <= n <= s.len(),
        n <= u.len(),
        forall|i: int| 0 <= i < n ==> #[trigger] s[i] == u[i],
    ensures
        gops(s, n) == gops(u, n),
    decreases n,
{
    if n > 0 {
        lemma_glast_ext(s, u, n);
        let l = glast(s, n);
        lemma_gops_ext(s, u, n - l);
    }
}

/// The operations of `s` then `t`'s first `m` slots: `s`'s then those of
/// `t`'s, when no vector operation's words run past `s` ([`gend`]).
pub proof fn lemma_gops_cat(s: Seq<Op>, t: Seq<Op>, m: int)
    requires
        gend(s),
        0 <= m <= t.len(),
    ensures
        gops(s + t, s.len() + m) == gops(s, s.len() as int) + gops(t, m),
    decreases m,
{
    let u = s + t;
    let n = s.len() as int;
    if m == 0 {
        lemma_gops_ext(s, u, n);
        assert(gops(s, n) + gops(t, 0) =~= gops(s, n));
    } else {
        let l = glast(t, m);
        if m >= 3 {
            lemma_grp_shift(s, t, m - 3);
            assert(u[n + m - 3] == t[m - 3]);
        } else if n + m >= 3 {
            assert(u[n + m - 3] == s[n + m - 3]);
        }
        if m >= 2 {
            lemma_grp_shift(s, t, m - 2);
            assert(u[n + m - 2] == t[m - 2]);
        } else if n + m >= 2 {
            assert(u[n + m - 2] == s[n + m - 2]);
        }
        assert(glast(u, n + m) == l);
        assert(u[n + m - l] == t[m - l]);
        assert(u[n + m - 1] == t[m - 1]);
        assert(gop(u, n + m) == gop(t, m));
        lemma_gops_cat(s, t, m - l);
        assert(gops(u, n + m) == gops(u, n + m - l).push(gop(u, n + m)));
        assert(gops(t, m) == gops(t, m - l).push(gop(t, m)));
        assert((gops(s, n) + gops(t, m - l)).push(gop(t, m)) =~= gops(s, n) + gops(t, m - l).push(gop(t, m)));
    }
}

/// No vector operation's words run past `s + t` when none run past
/// either.
pub proof fn lemma_gend_cat(s: Seq<Op>, t: Seq<Op>)
    requires
        gend(s),
        gend(t),
    ensures
        gend(s + t),
{
    let u = s + t;
    let n = s.len() as int;
    assert forall|i: int| 0 <= i && u.len() - 2 <= i < u.len() && multi(#[trigger] u[i]) implies i + alen(u[i]) <= u.len() by {
        if i < n {
            assert(u[i] == s[i]);
        } else {
            assert(u[i] == t[i - n]);
        }
    }
}

/// One operation of one word, read back: itself.
pub proof fn lemma_gops_one(o: Op)
    requires
        !multi(o),
    ensures
        gops(seq![o], 1) == seq![o],
        gend(seq![o]),
{
    super::lemma_lift_a64(o);
    assert(gops(seq![o], 0) == Seq::<Op>::empty());
    assert(gops(seq![o], 1) =~= seq![o]);
}

/// A vector operation's slots ([`vslots`]), read back: itself.
pub proof fn lemma_gops_v(o: Op)
    requires
        multi(o),
    ensures
        vslots(o).len() == alen(o),
        gops(vslots(o), alen(o)) == seq![o],
        gend(vslots(o)),
{
    let s = vslots(o);
    lemma_alen(o);
    lemma_a64s(o);
    assert forall|j: int| 1 <= j < alen(s[0]) implies a64(#[trigger] s[0 + j]) == a64s(s[0])[j] by {
        lemma_a64_lift(a64s(o)[j]);
    }
    assert(grp(s, 0));
    assert(glast(s, alen(o)) == alen(o));
    assert(gops(s, 0) == Seq::<Op>::empty());
    assert(gops(s, alen(o)) =~= seq![o]);
    assert forall|i: int| 0 <= i && s.len() - 2 <= i < s.len() && multi(#[trigger] s[i]) implies i + alen(s[i]) <= s.len() by {
        if i > 0 {
            lemma_lift_one(a64s(o)[i]);
        }
    }
}

/// An operation pushed leaves the positions of those before it, and ends
/// its own words after them.
pub proof fn lemma_pos_push(os: Seq<Op>, o: Op, q: int)
    requires
        q <= os.len(),
    ensures
        pos(os.push(o), q) == pos(os, q),
        pos(os.push(o), os.len() as int + 1) == wlen(os) + alen(o),
{
    lemma_pos_push_to(os, o, q);
    lemma_pos_push_to(os, o, os.len() as int);
    assert(os.push(o)[os.len() as int] == o);
}

/// [`lemma_pos_push`]'s first part.
proof fn lemma_pos_push_to(os: Seq<Op>, o: Op, n: int)
    requires
        n <= os.len(),
    ensures
        pos(os.push(o), n) == pos(os, n),
    decreases (if n > 0 {
        n
    } else {
        0
    }),
{
    if n > 0 {
        lemma_pos_push_to(os, o, n - 1);
        assert(os.push(o)[n - 1] == os[n - 1]);
    }
}

/// The operations of the first `n` slots are their words: every
/// operation's words are its slots' lowerings, from its [`pos`], and the
/// last ends at `n`.
#[verifier::spinoff_prover]
pub proof fn lemma_gops(s: Seq<Op>, n: int)
    requires
        0 <= n <= s.len(),
    ensures
        wlen(gops(s, n)) == n,
        forall|q: int, j: int|
            0 <= q < gops(s, n).len() && 0 <= j < alen(gops(s, n)[q]) ==> 0 <= pos(gops(s, n), q) + j < n && a64(
                s[pos(gops(s, n), q) + j],
            ) == #[trigger] a64s(gops(s, n)[q])[j],
    decreases n,
{
    // Headroom (BT-link S1): the operations' encodings are read only
    // through the lemmas below, never unfolded here.
    hide(a64);
    hide(a64s);
    hide(alen);
    lemma_pos(gops(s, n), 0);
    if n > 0 {
        let l = glast(s, n);
        let g0 = gops(s, n - l);
        let o = gop(s, n);
        let g = g0.push(o);
        assert(gops(s, n) == g);
        lemma_gops(s, n - l);
        lemma_alen(o);
        lemma_a64s(o);
        if l == 1 {
            lemma_lift_one(a64(s[n - 1]));
            lemma_a64_lift(a64(s[n - 1]));
        }
        assert(alen(o) == l);
        lemma_pos_push(g0, o, g0.len() as int);
        assert forall|q: int, j: int| 0 <= q < g.len() && 0 <= j < alen(g[q]) implies 0 <= pos(g, q) + j < n && a64(
            s[pos(g, q) + j],
        ) == #[trigger] a64s(g[q])[j] by {
            lemma_pos_push(g0, o, q);
            if q < g0.len() {
                assert(g[q] == g0[q]);
            } else {
                assert(g[q] == o);
                if l > 1 && j > 0 {
                    assert(grp(s, n - l));
                    assert(a64(s[(n - l) + j]) == a64s(s[n - l])[j]);
                }
            }
        }
    }
}

// ---------------------------------------------------------------------
// Where operations start.

/// [`pos`] is one to one.
pub proof fn lemma_pos_inj(os: Seq<Op>, a: int, b: int)
    requires
        pos(os, a) == pos(os, b),
    ensures
        a == b,
{
    if a < b {
        lemma_pos_mono(os, a, b);
    } else if b < a {
        lemma_pos_mono(os, b, a);
    }
}

/// The operation that starts at word `t`.
pub open spec fn oat(os: Seq<Op>, t: int) -> int {
    choose|q: int| pos(os, q) == t
}

/// [`oat`] is the operation that starts there.
pub proof fn lemma_oat(os: Seq<Op>, t: int, q: int)
    requires
        pos(os, q) == t,
    ensures
        oat(os, t) == q,
        pos(os, oat(os, t)) == t,
{
    let r = oat(os, t);
    assert(pos(os, r) == t);
    lemma_pos_inj(os, r, q);
}

/// A word of the code of `os` is a word of some operation of `os`, at or
/// before `n`.
proof fn lemma_cover(os: Seq<Op>, t: int, n: int)
    requires
        0 <= t < pos(os, n),
        0 <= n <= os.len(),
    ensures
        exists|q: int| 0 <= q < n && #[trigger] pos(os, q) <= t < pos(os, q) + alen(os[q]),
    decreases n,
{
    lemma_pos(os, 0);
    if n > 0 {
        lemma_pos(os, n - 1);
        if t >= pos(os, n - 1) {
            assert(pos(os, n - 1) <= t < pos(os, n - 1) + alen(os[n - 1]));
        } else {
            lemma_cover(os, t, n - 1);
            let q = choose|q: int| 0 <= q < n - 1 && #[trigger] pos(os, q) <= t < pos(os, q) + alen(os[q]);
            assert(0 <= q < n && pos(os, q) <= t < pos(os, q) + alen(os[q]));
        }
    }
}

/// A word that is no vector operation's later word ([`a64_inner`]) is an
/// operation's first: some operation starts there.
pub proof fn lemma_first(os: Seq<Op>, is: Seq<Insn>, t: int)
    requires
        codes(os, is),
        0 <= t < is.len(),
        !a64_inner(is[t]),
    ensures
        0 <= oat(os, t) < os.len(),
        pos(os, oat(os, t)) == t,
{
    lemma_cover(os, t, os.len() as int);
    let q = choose|q: int| 0 <= q < os.len() && #[trigger] pos(os, q) <= t < pos(os, q) + alen(os[q]);
    let j = t - pos(os, q);
    assert(is[pos(os, q) + j] == a64s(os[q])[j]);
    lemma_alen(os[q]);
    if j > 0 {
        lemma_a64s_inner(os[q], j);
    }
    lemma_oat(os, t, q);
}

/// Some operation starts at every branch target of the code of `os` under
/// the flags rule: before the code a word an operation, past it likewise,
/// and in it a [`land`](super::land).
pub proof fn lemma_target(os: Seq<Op>, is: Seq<Insn>, t: int)
    requires
        codes(os, is),
        lands(is, t),
    ensures
        pos(os, oat(os, t)) == t,
        (0 <= t < is.len()) == (0 <= oat(os, t) < os.len()),
{
    if t < 0 {
        lemma_pos(os, t);
        lemma_oat(os, t, t);
    } else if t >= is.len() {
        let q = os.len() + (t - is.len());
        lemma_pos(os, q);
        lemma_oat(os, t, q);
    } else {
        lemma_first(os, is, t);
    }
    lemma_pos_in(os, oat(os, t));
}

// ---------------------------------------------------------------------
// The relink.

/// Operation `q` of `os` with a branch's offset field the operations from
/// it to the operation that starts at its word target ([`oat`]).
pub open spec fn relink_op(os: Seq<Op>, q: int) -> Op {
    let w = pos(os, q);
    match os[q] {
        Op::Jump { imm } => Op::Jump { imm: fld(oat(os, w + simm(imm, 26)) - q, 26) },
        Op::Br { cond, imm } => Op::Br { cond, imm: fld(oat(os, w + simm(imm, 19)) - q, 19) },
        Op::BrPos { nz, imm } => Op::BrPos { nz, imm: fld(oat(os, w + simm(imm, 19)) - q, 19) },
        Op::BrW { r, nz, imm } => Op::BrW { r, nz, imm: fld(oat(os, w + simm(imm, 19)) - q, 19) },
        Op::BrX { r, nz, imm } => Op::BrX { r, nz, imm: fld(oat(os, w + simm(imm, 19)) - q, 19) },
        o => o,
    }
}

/// `os` with every branch relinked ([`relink_op`]).
pub open spec fn relink(os: Seq<Op>) -> Seq<Op> {
    Seq::new(os.len(), |q: int| relink_op(os, q))
}

/// A relink keeps every operation's kind and words, so its positions.
pub proof fn lemma_relink_pos(os: Seq<Op>, q: int)
    ensures
        relink(os).len() == os.len(),
        pos(relink(os), q) == pos(os, q),
    decreases (if q > 0 {
        q
    } else {
        0
    }),
{
    let r = relink(os);
    if q > os.len() {
        lemma_relink_pos(os, os.len() as int);
    } else if q > 0 {
        lemma_relink_pos(os, q - 1);
        assert(r[q - 1] == relink_op(os, q - 1));
        assert(alen(r[q - 1]) == alen(os[q - 1]));
    }
}

/// The distance arithmetic of one relinked branch: from word `w` its
/// `bits`-bit field `imm` goes to word `t`, which operation `p` starts;
/// the operations from `q` (at `w`) to `p` fit the field, and the words
/// from `w` to `t` are `imm` again.
#[verifier::spinoff_prover]
proof fn lemma_relink_d(os: Seq<Op>, q: int, imm: u32, bits: nat, t: int, p: int)
    requires
        bits == 19 || bits == 26,
        imm < super::super::check::pow2(bits),
        t == pos(os, q) + simm(imm, bits),
        pos(os, p) == t,
    ensures
        fld(p - q, bits) < super::super::check::pow2(bits),
        simm(fld(p - q, bits), bits) == p - q,
        fld(t - pos(os, q), bits) == imm,
        dfits(t - pos(os, q), bits),
{
    super::super::check::lemma_pow2();
    lemma_simm_fits(imm, bits);
    lemma_fld_simm(imm, bits);
    if p >= q {
        lemma_pos_mono(os, q, p);
    } else {
        lemma_pos_mono(os, p, q);
    }
    assert(dfits(p - q, bits));
    lemma_simm_fld(p - q, bits);
}

/// A branch of `os`, relinked: its field fits ([`nwf`], [`nfits`]), placed
/// it is the code's branch, and it goes to the operation that starts at
/// that branch's target.
#[verifier::spinoff_prover]
proof fn lemma_relink_br(os: Seq<Op>, is: Seq<Insn>, q: int)
    requires
        codes(os, is),
        0 <= q < os.len(),
        nbranch(os[q]),
        wf(is[pos(os, q)]) || wf_bt(is[pos(os, q)]),
        aflag_at(is, pos(os, q)),
    ensures
        is[pos(os, q)] == a64(os[q]),
        nwf(relink(os)[q]),
        nfits(relink(os), q),
        a64_at(relink(os), q) == is[pos(os, q)],
        ntarget(q, relink(os)[q]) == oat(os, target(pos(os, q), is[pos(os, q)])),
        pos(os, oat(os, target(pos(os, q), is[pos(os, q)]))) == target(pos(os, q), is[pos(os, q)]),
{
    let o = os[q];
    let w = pos(os, q);
    let r = relink(os);
    super::super::check::lemma_pow2();
    assert(is[pos(os, q) + 0] == a64s(o)[0]);
    lemma_a64s(o);
    let i = is[w];
    assert(i == a64(o));
    lemma_lift_a64(o);
    lemma_a64_lift(i);
    lemma_nwf(o);
    let t = target(w, i);
    assert(i is B || is_cond(i));
    lemma_target(os, is, t);
    let p = oat(os, t);
    assert(r[q] == relink_op(os, q));
    lemma_relink_pos(os, q);
    lemma_relink_pos(os, p);
    lemma_relink_pos(os, q + (p - q));
    match o {
        Op::Jump { imm } => lemma_relink_d(os, q, imm, 26, t, p),
        Op::Br { imm, .. } => lemma_relink_d(os, q, imm, 19, t, p),
        Op::BrPos { imm, .. } => lemma_relink_d(os, q, imm, 19, t, p),
        Op::BrW { imm, .. } => lemma_relink_d(os, q, imm, 19, t, p),
        Op::BrX { imm, .. } => lemma_relink_d(os, q, imm, 19, t, p),
        _ => {},
    }
}

/// The relinked operations, placed, are the code of `os`: every word.
#[verifier::spinoff_prover]
proof fn lemma_relink_word(os: Seq<Op>, is: Seq<Insn>, q: int, j: int)
    requires
        codes(os, is),
        0 <= q < os.len(),
        0 <= j < alen(os[q]),
        forall|pc: int| 0 <= pc < is.len() ==> wf(#[trigger] is[pc]) || wf_bt(is[pc]),
        forall|pc: int| 0 <= pc < is.len() ==> #[trigger] aflag_at(is, pc),
    ensures
        0 <= pos(os, q) + j < is.len(),
        a64_placed(relink(os))[pos(os, q) + j] == is[pos(os, q) + j],
{
    let r = relink(os);
    let o = os[q];
    lemma_relink_pos(os, q);
    assert(r[q] == relink_op(os, q));
    assert(alen(r[q]) == alen(o));
    lemma_placed_word(r, q, j);
    lemma_relink_pos(os, r.len() as int);
    lemma_a64_ats(r, q);
    lemma_alen(o);
    lemma_a64s(o);
    assert(is[pos(os, q) + j] == a64s(o)[j]);
    if nbranch(o) {
        assert(is[pos(os, q) + 0] == a64s(o)[0]);
        lemma_relink_br(os, is, q);
    } else if !multi(o) {
        assert(r[q] == o);
    }
}

/// A relinked `Br` comes after a writer of the flags or a `Br`: its
/// word's `b.cond` comes after a writer's or a `b.cond`'s, which is no
/// vector operation's later word, so the last word of an operation of one.
#[verifier::spinoff_prover]
proof fn lemma_relink_pre(os: Seq<Op>, is: Seq<Insn>, q: int)
    requires
        codes(os, is),
        0 <= q < os.len(),
        relink(os)[q] is Br,
        aflag_at(is, pos(os, q)),
    ensures
        1 <= q,
        nsets(relink(os)[q - 1]) || relink(os)[q - 1] is Br,
{
    let r = relink(os);
    assert(r[q] == relink_op(os, q));
    let w = pos(os, q);
    lemma_pos(os, q);
    assert(is[w + 0] == a64s(os[q])[0]);
    lemma_a64s(os[q]);
    lemma_pos(os, 0);
    if q == 0 {
        assert(w == 0);
    }
    let p = q - 1;
    lemma_pos(os, p);
    lemma_alen(os[p]);
    lemma_a64s(os[p]);
    let j = alen(os[p]) - 1;
    assert(pos(os, p) + j == w - 1);
    assert(is[pos(os, p) + j] == a64s(os[p])[j]);
    if multi(os[p]) {
        lemma_a64s_inner(os[p], j);
    }
    assert(r[p] == relink_op(os, p));
}

/// A relinked branch does not go to a `Br`: it goes to the operation that
/// starts at its word's target, a `land`, so no `b.cond`.
#[verifier::spinoff_prover]
proof fn lemma_relink_to(os: Seq<Op>, is: Seq<Insn>, p: int)
    requires
        codes(os, is),
        0 <= p < os.len(),
        nbranch(relink(os)[p]),
        wf(is[pos(os, p)]) || wf_bt(is[pos(os, p)]),
        aflag_at(is, pos(os, p)),
    ensures
        !(0 <= ntarget(p, relink(os)[p]) < relink(os).len() && relink(os)[ntarget(p, relink(os)[p])] is Br),
{
    let r = relink(os);
    assert(r[p] == relink_op(os, p));
    lemma_relink_pos(os, 0);
    lemma_relink_br(os, is, p);
    let u = ntarget(p, r[p]);
    if 0 <= u < r.len() {
        lemma_pos_in(os, u);
        assert(r[u] == relink_op(os, u));
        assert(is[pos(os, u) + 0] == a64s(os[u])[0]);
        lemma_a64s(os[u]);
    }
}

/// The flags rule of the relinked operations ([`lemma_relink_pre`],
/// [`lemma_relink_to`]).
proof fn lemma_relink_flags(os: Seq<Op>, is: Seq<Insn>)
    requires
        codes(os, is),
        forall|pc: int| 0 <= pc < is.len() ==> wf(#[trigger] is[pc]) || wf_bt(is[pc]),
        forall|pc: int| 0 <= pc < is.len() ==> #[trigger] aflag_at(is, pc),
    ensures
        nflags_ok(relink(os)),
{
    let r = relink(os);
    lemma_relink_pos(os, 0);
    assert forall|q: int| 0 <= q < r.len() && #[trigger] r[q] is Br implies 1 <= q && (nsets(r[q - 1]) || r[q - 1] is Br) by {
        lemma_pos_in(os, q);
        lemma_relink_pre(os, is, q);
    }
    assert forall|p: int| 0 <= p < r.len() && nbranch(#[trigger] r[p]) implies !(0 <= ntarget(p, r[p]) < r.len()
        && r[ntarget(p, r[p])] is Br) by {
        lemma_pos_in(os, p);
        lemma_relink_to(os, is, p);
    }
}

/// Every relinked branch of code that starts with the landing pad, under
/// the flags rule and certified (every branch's target in the code,
/// `check::succ_ok`), goes to an operation after the first and before
/// the end: its target is a [`land`](super::land), so not word 0, and
/// the operation that starts there is inside.
pub proof fn lemma_relink_into(os: Seq<Op>, is: Seq<Insn>, ws: Seq<u32>, fs: Seq<Facts>, w: u32)
    requires
        codes(os, is),
        cert(ws, is, fs, w),
        aflags_ok(is),
        is[0] == Insn::Bti,
    ensures
        forall|q: int|
            0 <= q < os.len() && nbranch(#[trigger] relink(os)[q]) ==> 1 <= ntarget(q, relink(os)[q]) < os.len(),
{
    reveal(aflags_ok);
    let r = relink(os);
    assert forall|q: int| 0 <= q < os.len() && nbranch(#[trigger] r[q]) implies 1 <= ntarget(q, r[q]) < os.len() by {
        assert(r[q] == relink_op(os, q));
        lemma_pos_in(os, q);
        let pc = pos(os, q);
        assert(wf(is[pc]));
        assert(aflag_at(is, pc));
        assert(succ_ok(is, fs, pc));
        lemma_relink_br(os, is, q);
        let t = target(pc, is[pc]);
        lemma_target(os, is, t);
        lemma_pos(os, 0);
    }
}

/// [`lemma_relink_into`] for the backtracking code: certified by
/// `btcheck::cert_bt`, whose `succ_bt` keeps every branch's target in the
/// code as `succ_ok` does.
pub proof fn lemma_relink_into_bt(os: Seq<Op>, is: Seq<Insn>, ws: Seq<u32>, fs: Seq<BtFacts>, sh: Shape)
    requires
        codes(os, is),
        cert_bt(ws, is, fs, sh),
        aflags_ok(is),
        is[0] == Insn::Bti,
    ensures
        forall|q: int|
            0 <= q < os.len() && nbranch(#[trigger] relink(os)[q]) ==> 1 <= ntarget(q, relink(os)[q]) < os.len(),
{
    reveal(aflags_ok);
    let r = relink(os);
    assert forall|q: int| 0 <= q < os.len() && nbranch(#[trigger] r[q]) implies 1 <= ntarget(q, r[q]) < os.len() by {
        assert(r[q] == relink_op(os, q));
        lemma_pos_in(os, q);
        let pc = pos(os, q);
        assert(wf_bt(is[pc]));
        assert(aflag_at(is, pc));
        assert(succ_bt(is, fs, sh, pc));
        lemma_relink_br(os, is, q);
        let t = target(pc, is[pc]);
        lemma_target(os, is, t);
        lemma_pos(os, 0);
    }
}

/// A branch of `os` relinked goes to the operation that starts at its
/// word's target, under the flags rule: what a placement that finds that
/// operation by its word (`x64::xemit`) relies on.
pub proof fn lemma_relink_at(os: Seq<Op>, is: Seq<Insn>, q: int)
    requires
        codes(os, is),
        forall|pc: int| 0 <= pc < is.len() ==> wf(#[trigger] is[pc]) || wf_bt(is[pc]),
        aflags_ok(is),
        0 <= q < os.len(),
        nbranch(os[q]),
    ensures
        pos(os, ntarget(q, relink(os)[q])) == target(pos(os, q), a64(os[q])),
{
    reveal(aflags_ok);
    assert(forall|pc: int| 0 <= pc < is.len() ==> #[trigger] aflag_at(is, pc));
    lemma_pos_in(os, q);
    assert(is[pos(os, q) + 0] == a64s(os[q])[0]);
    lemma_a64s(os[q]);
    lemma_relink_br(os, is, q);
}

/// The emitters' code, read as operations `os` whose code it is
/// ([`codes`]), under the flags rule (`op::aflags_ok`) and with every
/// instruction in a profile's subset: relinked, the operations' branch
/// fields fit placed ([`nwf_code`]), their placed code is the code, and
/// they keep the flags rule ([`nflags_ok`]). The relink keeps each
/// operation that is not a branch.
pub proof fn lemma_relink(os: Seq<Op>, is: Seq<Insn>)
    requires
        codes(os, is),
        forall|pc: int| 0 <= pc < is.len() ==> wf(#[trigger] is[pc]) || wf_bt(is[pc]),
        aflags_ok(is),
    ensures
        relink(os).len() == os.len(),
        forall|q: int| 0 <= q < os.len() && !nbranch(os[q]) ==> #[trigger] relink(os)[q] == os[q],
        nwf_code(relink(os)),
        a64_placed(relink(os)) == is,
        nflags_ok(relink(os)),
{
    reveal(aflags_ok);
    let r = relink(os);
    assert(forall|pc: int| 0 <= pc < is.len() ==> #[trigger] aflag_at(is, pc));
    lemma_relink_pos(os, os.len() as int);
    assert forall|q: int| 0 <= q < os.len() implies nwf(#[trigger] r[q]) && nfits(r, q) by {
        assert(r[q] == relink_op(os, q));
        lemma_pos_in(os, q);
        if nbranch(os[q]) {
            assert(is[pos(os, q) + 0] == a64s(os[q])[0]);
            lemma_relink_br(os, is, q);
        }
    }
    assert(a64_placed(r).len() == is.len()) by {
        super::lemma_placed_len(r);
    }
    assert forall|x: int| 0 <= x < is.len() implies #[trigger] a64_placed(r)[x] == is[x] by {
        lemma_cover(os, x, os.len() as int);
        let q = choose|q: int| 0 <= q < os.len() && #[trigger] pos(os, q) <= x < pos(os, q) + alen(os[q]);
        lemma_relink_word(os, is, q, x - pos(os, q));
    }
    assert(a64_placed(r) =~= is);
    lemma_relink_flags(os, is);
}

} // verus!
