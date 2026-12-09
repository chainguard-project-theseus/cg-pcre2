//! The backtracking JIT's emitter (layer 1): a VM program's code built
//! from the templates `btvalidate`'s builders are proved to emit
//! (`btsim::tmpl`, `back_insns`, `resume_insns`), so the code is
//! `btsim::bt_code` of the program as it is built. The builders push
//! operations (`op::Ops`), whose aarch64 lowering is that code, and its
//! words are each operation's lowering, encoded (`Ops::words`).
//!
//! [`emit`] makes the class map ([`class_map`]: the units refined by every
//! unit test of the program, as `btenc::encode`'s first pass refines
//! them), lays out the program ([`emit_layout`]: `btvalidate::layout_e`
//! and `place_x`, the sites, the data, each local item's class sets and
//! each template's place from its length in closed form), then appends
//! each template at its place ([`emit_insns`]). Every target is known
//! before it is used, so nothing is fixed up. What the code is
//! (`btsim::bt_code_u`) is proved: the class sets are the items' (the map
//! refines them, `btvalidate::lemma_sets_ok`), the sites agree both ways,
//! the charges pay for every block (`btenc::charges`, `blocks_ok`), the
//! last template does not fall off the code (`wf_ranges`), and each
//! template lands where the layout put it (`placed`).
//!
//! The certificate (JS1, JS2) is proved too: the facts `btcert::bt_facts`
//! gives each template certify the code the layout places exactly
//! (`btcert::lemma_bt_cert`), every instruction in the backtracking
//! profile. So [`emit`] ensures `btvalidate::bt_program_code` of its
//! words, what `btcall::lemma_bt_native` (JS3') takes, for every program
//! it takes, with nothing checked at runtime. The only refusals are the
//! stated limits of layer 1 (`btvalidate::layout_e`, [`class_map`],
//! `MAX_WORDS`).

// Word indexes are below `MAX_WORDS`, block words below 4096, classes
// below 256 and sites below 0x400.
#![allow(clippy::cast_possible_truncation)]
// Verus states what a `match` returns where `matches!` would hide it, and
// specifies `Vec::push` (the prologue is pushed word by word, not `vec!`).
#![allow(clippy::manual_range_contains, clippy::vec_init_then_push)]
#![cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]

pub(crate) mod flags;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btcall::words_bt;
#[cfg(verus_keep_ghost)]
use super::btcert::{bt_exact, bt_facts, lemma_bt_cert, res_end};
#[cfg(verus_keep_ghost)]
use super::btcheck::Facts;
use super::btcheck::Shape;
#[cfg(verus_keep_ghost)]
use super::btcheck::{cert_bt, ok_bt, succ_bt};
#[cfg(test)]
use super::btcheck::{cert_local_bt, pinned_facts_bt};
#[cfg(verus_keep_ghost)]
use super::btenc::Ctx;
#[cfg(any(test, verus_keep_ghost))]
use super::btenc::MAX_WORDS;
use super::btenc::{B_END, BtCode, V0, reads_nl, refine};
#[cfg(verus_keep_ghost)]
use super::btlowered::{
    cx, lemma_back, lemma_cat, lemma_prologue, lemma_resume, lemma_tmpl, lowered, words_lowered,
};
#[cfg(verus_keep_ghost)]
use super::btsim::{BtLay, d0, item_units, nl_unit, nv, tests_ok, unit_ok};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    back_insns, bt_code_u, charges_ok, falls, inst_ok, nsites, prologue_insns, resume_insns,
    skip_ok, tmpl, vec_ok,
};
use super::btvalidate::{
    BtLayout, b_to_x, back_b, entry_x, item_ok_x, item_units_x, layout_e, nl_unit_x, nv_x, place_x,
    pro_calls_x, resume_b, tmpl_b, unit_ok_x,
};
#[cfg(verus_keep_ghost)]
use super::btvalidate::{
    back_len, bail_map, bt_program_code, bt_program_insns, lemma_back_len,
    lemma_make_bt_program_code, lemma_resume_len, lemma_sites_lay, refines, refines_b, res_at,
    resume_len,
};
#[cfg(verus_keep_ghost)]
use super::check::{Insn, cond_bits, enc, wf_bt};
#[cfg(verus_keep_ghost)]
use super::op::aflags_ok;
#[cfg(verus_keep_ghost)]
use super::op::x64::xbtn::x64_bt_ops;
#[cfg(verus_keep_ghost)]
use super::op::x64::{lemma_relink_entry, lemma_relink_kinds, xkind, xkinds_bt};
use super::op::{Op, Ops};
#[cfg(verus_keep_ghost)]
use super::op::{a64_placed, link, nflags_ok, nwf_code, regs};
#[cfg(verus_keep_ghost)]
use super::sim::at_code;
use crate::vm::prog::{Inst, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{ctx_ok, no_verb};

verus! {

broadcast use super::btsim::lemma_bchk_len, super::btsim::lemma_bk, super::btsim::lemma_vs_len;

/// The first `m` unit tests of `inst` are refined by the class map `cls`.
pub(crate) open spec fn refines_to(p: Program<u8>, inst: Inst, cls: Seq<u8>, m: int) -> bool {
    forall|j: int, u: int, v: int|
        #![trigger unit_ok(p, inst, j, u), unit_ok(p, inst, j, v)]
        0 <= j < m && 0 <= u < 256 && 0 <= v < 256 && cls[u] == cls[v] ==> unit_ok(p, inst, j, u) == unit_ok(
            p,
            inst,
            j,
            v,
        )
}

/// A map that refines `old` refines what `old` refines.
proof fn lemma_refines_kept(p: Program<u8>, inst: Inst, old: Seq<u8>, new: Seq<u8>, m: int)
    requires
        refines_to(p, inst, old, m),
        forall|u: int, v: int| 0 <= u < 256 && 0 <= v < 256 && #[trigger] new[u] == #[trigger] new[v] ==> old[u] == old[v],
    ensures
        refines_to(p, inst, new, m),
{
    assert forall|j: int, u: int, v: int|
        0 <= j < m && 0 <= u < 256 && 0 <= v < 256 && new[u] == new[v] implies #[trigger] unit_ok(p, inst, j, u)
        == #[trigger] unit_ok(p, inst, j, v) by {
        assert(old[u] == old[v]);
    }
}

/// The class map `btenc::encode` makes for `p`: the units refined, in
/// instruction order, by each unit test of each anchor (its newline unit,
/// for a single-unit newline), word boundary (the word units of the
/// program's tables) and local item, so the map refines every unit test
/// of the program ([`refines`]); `None` for an instruction the encoder
/// does not take as a local item. A unit test no unit passes, such as a
/// UTF program's caseless character above U+00FF, is taken (BT-nounit).
pub(crate) fn class_map(p: &Program<u8>) -> (r: Option<(Vec<u8>, u32)>)
    ensures
        r matches Some((cls, n)) ==> {
            &&& cls@.len() == 256
            &&& 1 <= n <= 256
            &&& forall|u: int| 0 <= u < 256 ==> (#[trigger] cls@[u] as int) < n
            &&& forall|k: int|
                0 <= k < p.insts@.len() && #[trigger] tests_ok(*p, p.insts@[k]) ==> refines(*p, p.insts@[k], cls@)
        },
{
    let mut cls: Vec<u8> = Vec::with_capacity(256);
    while cls.len() < 256
        invariant
            cls@.len() <= 256,
            forall|u: int| 0 <= u < cls@.len() ==> #[trigger] cls@[u] == 0,
        decreases 256 - cls@.len(),
    {
        cls.push(0);
    }
    let mut ncl: u32 = 1;
    let n = p.insts.len();
    let mut k = 0;
    while k < n
        invariant
            n == p.insts@.len(),
            k <= n,
            cls@.len() == 256,
            1 <= ncl <= 256,
            forall|u: int| 0 <= u < 256 ==> (#[trigger] cls@[u] as int) < ncl,
            forall|q: int| 0 <= q < k && #[trigger] tests_ok(*p, p.insts@[q]) ==> refines(*p, p.insts@[q], cls@),
        decreases n - k,
    {
        let inst = p.insts[k];
        let tested = match inst {
            Inst::Split { .. } | Inst::Jump(_) | Inst::Fail | Inst::Match | Inst::SetStart | Inst::Save(_)
            | Inst::Capture { .. } | Inst::RegSavePos { .. } | Inst::RegSet { .. } | Inst::Backref { .. }
            | Inst::BackrefList { .. } | Inst::RepeatOne { .. } | Inst::LookStart { .. } | Inst::LookEnd | Inst::AtomicStart | Inst::AtomicEnd
            | Inst::Verb { .. } | Inst::Cond { .. } | Inst::Repeat { .. } | Inst::NullCheck { .. } | Inst::RegIncr { .. }
            | Inst::Recurse { .. } | Inst::GroupEnd { .. } | Inst::AnyNewline | Inst::ScriptRun { .. } | Inst::Callout(_)
            | Inst::LiteralAlt { .. } | Inst::BackrefWide { .. } | Inst::AnyWide { .. } | Inst::NlWide | Inst::ExtGrapheme => false,
            Inst::Assert(an) => {
                let nl = nl_unit_x(p.newline);
                if reads_nl(an) && nl == 0x100 {
                    return None;
                }
                nl < 0x100
            },
            Inst::WordBoundary { .. } => true,
            // BT-propw (#2094): its units below 0x80, by the property.
            Inst::PropWide { .. } => {
                if !super::btpropw::pw_tested_x(inst) {
                    return None;
                }
                true
            },
            Inst::AnyNotNewline if super::btcrlf::crlf_item_x(p, k) => false,
            _ => {
                if !item_ok_x(p, inst, true) {
                    return None;
                }
                true
            },
        };
        if tested {
            let units = item_units_x(p, inst);
            let mut j = 0;
            while j < units
                invariant
                    n == p.insts@.len(),
                    k < n,
                    inst == p.insts@[k as int],
                    tests_ok(*p, inst),
                    units as int == item_units(*p, inst),
                    j <= units,
                    cls@.len() == 256,
                    1 <= ncl <= 256,
                    forall|u: int| 0 <= u < 256 ==> (#[trigger] cls@[u] as int) < ncl,
                    forall|q: int| 0 <= q < k && #[trigger] tests_ok(*p, p.insts@[q]) ==> refines(*p, p.insts@[q], cls@),
                    refines_to(*p, inst, cls@, j as int),
                decreases units - j,
            {
                let mut pred: Vec<bool> = Vec::with_capacity(256);
                let mut u: u32 = 0;
                while u < 256
                    invariant
                        tests_ok(*p, inst),
                        (j as int) < item_units(*p, inst),
                        u <= 256,
                        pred@.len() == u,
                        forall|w: int| 0 <= w < u ==> #[trigger] pred@[w] == unit_ok(*p, inst, j as int, w),
                    decreases 256 - u,
                {
                    let b = unit_ok_x(p, inst, j, u);
                    pred.push(b);
                    u += 1;
                }
                // A test no unit passes (BT-nounit) refines nothing and is
                // taken: its class sets are empty (`btvalidate::sets_of`,
                // `btvalidate::lemma_sets_empty`), so it fails on every
                // unit, and in a UTF program it fails on every unit below
                // 0x80 in UTF mode too (`btutf::lemma_no_unit_utf`).
                let ghost old = cls@;
                let (c2, m2) = refine(&cls, &pred);
                proof {
                    assert forall|q: int| 0 <= q < k && #[trigger] tests_ok(*p, p.insts@[q]) implies refines(
                        *p,
                        p.insts@[q],
                        c2@,
                    ) by {
                        let iq = p.insts@[q];
                        assert(refines(*p, iq, old));
                        assert(refines_to(*p, iq, old, item_units(*p, iq)));
                        lemma_refines_kept(*p, iq, old, c2@, item_units(*p, iq));
                    }
                    lemma_refines_kept(*p, inst, old, c2@, j as int);
                    assert forall|jj: int, u: int, v: int|
                        0 <= jj < j + 1 && 0 <= u < 256 && 0 <= v < 256 && c2@[u] == c2@[v] implies #[trigger] unit_ok(
                        *p,
                        inst,
                        jj,
                        u,
                    ) == #[trigger] unit_ok(*p, inst, jj, v) by {
                        if jj == j {
                            assert(pred@[u] == pred@[v]);
                        }
                    }
                }
                cls = c2;
                ncl = m2;
                j += 1;
            }
            proof {
                assert(refines(*p, inst, cls@));
            }
        } else {
            proof {
                if tests_ok(*p, inst) {
                    assert(inst is Assert);
                    assert(nl_unit(p.newline) >= 256);
                    assert forall|j: int, u: int, v: int|
                        0 <= j < item_units(*p, inst) && 0 <= u < 256 && 0 <= v < 256 && cls@[u] == cls@[v] implies #[trigger] unit_ok(
                        *p,
                        inst,
                        j,
                        u,
                    ) == #[trigger] unit_ok(*p, inst, j, v) by {}
                }
            }
        }
        k += 1;
    }
    Some((cls, ncl))
}

/// The heads of the layout's blocks: each instruction's that charges.
#[cfg(test)]
pub(crate) fn charged_heads(l: &BtLayout) -> (r: Vec<usize>) {
    let n = l.heads.len();
    let mut r: Vec<usize> = Vec::with_capacity(n);
    let mut k = 0;
    while k < n
        decreases n - k,
    {
        if k < l.chg.len() && l.chg[k] > 0 {
            r.push(l.heads[k]);
        }
        k += 1;
    }
    r
}

/// The last instruction of a well-formed program does not fall off its
/// end (`wf_ranges`), so its template does not either. Nor is it a
/// callout point, which layer 1 takes only with something past it
/// (`btsim::inst_ok`, BT-callout-nop).
proof fn lemma_no_fall(p: Program<u8>, lay: BtLay)
    requires
        super::btwide::wf_ranges_w(&p),
        inst_ok(p, lay, p.insts@.len() - 1),
    ensures
        !falls(p, p.insts@.len() - 1),
{
    let k = p.insts@.len() - 1;
    match p.insts@[k] {
        Inst::Split { first, .. } => assert((first as int) < p.insts@.len()),
        Inst::Jump(t) => assert((t as int) < p.insts@.len()),
        Inst::Callout(_) => reveal(inst_ok),
        _ => {},
    }
}

/// Code at `q` stays there when more is appended.
proof fn lemma_at_code_ext(a: Seq<Insn>, b: Seq<Insn>, q: int, t: Seq<Insn>)
    requires
        at_code(a, q, t),
    ensures
        at_code(a + b, q, t),
{
    assert forall|j: int| 0 <= j < t.len() implies #[trigger] (a + b)[q + j] == t[j] by {
        assert(a[q + j] == t[j]);
    }
}

/// Code appended to `a` is at `a`'s end.
proof fn lemma_at_code_cat(a: Seq<Insn>, t: Seq<Insn>)
    ensures
        at_code(a + t, a.len() as int, t),
{
    assert forall|j: int| 0 <= j < t.len() implies #[trigger] (a + t)[a.len() + j] == t[j] by {}
}

/// The places of the layout `l` of `p` as `btvalidate::place_x` sets them:
/// each template after the one before, the first past the prologue, the
/// backtrack routine after the last, and each site's resume template at
/// [`res_at`], below `MAX_WORDS` in all.
pub(crate) open spec fn placed(p: Program<u8>, l: BtLay) -> bool {
    let n = p.insts@.len() as int;
    &&& l.heads[0] == 10
    &&& forall|q: int| 0 <= q < n - 1 ==> #[trigger] l.heads[q + 1] == l.heads[q] + tmpl(p, l, q).len()
    &&& l.back == l.heads[n - 1] + tmpl(p, l, n - 1).len()
    &&& forall|q: int| 0 <= q < n && #[trigger] l.site[q] != -1 ==> l.res[l.site[q]] == res_at(p, l, q)
    &&& res_at(p, l, n) <= 0x3_FFFF
}

/// Appends each instruction's template at its head to the prologue.
fn emit_tmpls(p: &Program<u8>, l: &BtLayout, is: &mut Ops)
    requires
        l.sized(*p),
        p.captures <= super::btenc::MAX_CAPS,
        forall|q: int| 0 <= q < p.insts@.len() ==> #[trigger] inst_ok(*p, l.lay(), q),
        placed(*p, l.lay()),
        old(is)@ == prologue_insns(l.lay()),
        old(is).low(),
    ensures
        final(is).low(),
        lowered(final(is)@, cx(l.lay())),
        at_code(final(is)@, 0, prologue_insns(l.lay())),
        final(is)@.len() == l.lay().back,
        forall|q: int|
            0 <= q < p.insts@.len() ==> 0 <= #[trigger] l.lay().heads[q] <= l.lay().back && at_code(
                final(is)@,
                l.lay().heads[q],
                tmpl(*p, l.lay(), q),
            ),
{
    let ghost lay = l.lay();
    let n = p.insts.len();
    proof {
        lemma_at_code_cat(Seq::<Insn>::empty(), prologue_insns(lay));
        lemma_prologue(lay, cx(lay));
        assert(Seq::<Insn>::empty() + prologue_insns(lay) =~= is@);
    }
    let mut k = 0;
    while k < n
        invariant
            l.sized(*p),
            l.lay() == lay,
            n == p.insts@.len(),
            p.captures <= super::btenc::MAX_CAPS,
            forall|q: int| 0 <= q < n ==> #[trigger] inst_ok(*p, lay, q),
            placed(*p, lay),
            k <= n,
            is.low(),
            at_code(is@, 0, prologue_insns(l.lay())),
            lowered(is@, cx(lay)),
            k < n ==> is@.len() == lay.heads[k as int],
            k == n ==> is@.len() == lay.back,
            forall|q: int| 0 <= q < k ==> 0 <= #[trigger] lay.heads[q] <= is@.len() && at_code(is@, lay.heads[q], tmpl(*p, lay, q)),
        decreases n - k,
    {
        let ghost before = is@;
        tmpl_b(is, p, l, k);
        proof {
            let t = tmpl(*p, lay, k as int);
            lemma_tmpl(*p, lay, k as int);
            lemma_cat(before, t, cx(lay));
            lemma_at_code_ext(before, t, 0, prologue_insns(lay));
            assert forall|q: int| 0 <= q < k + 1 implies 0 <= #[trigger] lay.heads[q] <= is@.len() && at_code(
                is@,
                lay.heads[q],
                tmpl(*p, lay, q),
            ) by {
                if q < k {
                    lemma_at_code_ext(before, t, lay.heads[q], tmpl(*p, lay, q));
                } else {
                    lemma_at_code_cat(before, t);
                }
            }
            if k + 1 < n {
                assert(lay.heads[k + 1] == lay.heads[k as int] + t.len());
            }
        }
        k += 1;
    }
}

/// Appends each site's resume template, in instruction order, to the
/// code up to the backtrack routine.
fn emit_resumes(p: &Program<u8>, l: &BtLayout, is: &mut Ops)
    requires
        laid(*p, *l),
        old(is)@.len() == res_at(*p, l.lay(), 0),
        lowered(old(is)@, cx(l.lay())),
        old(is).low(),
    ensures
        final(is).low(),
        lowered(final(is)@, cx(l.lay())),
        final(is)@.len() == res_at(*p, l.lay(), p.insts@.len() as int),
        final(is)@.len() >= old(is)@.len(),
        final(is)@.subrange(0, old(is)@.len() as int) == old(is)@,
        forall|s: int|
            0 <= s < nsites(l.lay()) ==> 0 <= #[trigger] l.lay().res[s] < final(is)@.len() && at_code(
                final(is)@,
                l.lay().res[s],
                resume_insns(*p, l.lay(), l.lay().sitek[s]),
            ),
{
    reveal(laid);
    let ghost lay = l.lay();
    let ghost start = is@;
    let n = p.insts.len();
    let ghost ns = l.sitek@.len();
    let mut k = 0;
    while k < n
        invariant
            l.sized(*p),
            l.lay() == lay,
            n == p.insts@.len(),
            ns == l.sitek@.len() == l.res@.len(),
            forall|q: int| 0 <= q < n ==> #[trigger] inst_ok(*p, lay, q),
            placed(*p, lay),
            forall|s: int| 0 <= s < nsites(lay) ==> 0 <= #[trigger] lay.sitek[s] < n && lay.site[lay.sitek[s]] == s,
            forall|q: int| 0 <= q < n ==> #[trigger] lay.site[q] == -1 || (0 <= lay.site[q] < nsites(lay) && lay.sitek[lay.site[q]] == q),
            k <= n,
            is.low(),
            is@.len() == res_at(*p, lay, k as int),
            is@.len() >= start.len(),
            is@.subrange(0, start.len() as int) == start,
            lowered(is@, cx(lay)),
            forall|s: int|
                0 <= s < nsites(lay) && lay.sitek[s] < k ==> 0 <= #[trigger] lay.res[s] < is@.len() && at_code(
                    is@,
                    lay.res[s],
                    resume_insns(*p, lay, lay.sitek[s]),
                ),
        decreases n - k,
    {
        let s = l.site[k];
        assert(lay.site[k as int] == if s == u32::MAX { -1int } else { s as int });
        assert(res_at(*p, lay, k + 1) == res_at(*p, lay, k as int) + if lay.site[k as int] != -1 {
            resume_len(*p, lay, k as int)
        } else {
            0int
        });
        if s != u32::MAX {
            assert((s as int) < ns);
            assert(lay.res[s as int] == res_at(*p, lay, k as int));
            let ghost before = is@;
            resume_b(is, p, l, k);
            proof {
                let t = resume_insns(*p, lay, k as int);
                lemma_resume(*p, lay, k as int);
                lemma_cat(before, t, cx(lay));
                lemma_resume_len(*p, lay, k as int);
                reveal(inst_ok);
                assert(inst_ok(*p, lay, k as int));
                lemma_at_code_cat(before, t);
                assert(is@.subrange(0, start.len() as int) =~= start) by {
                    assert(before.subrange(0, start.len() as int) == start);
                }
                assert forall|z: int| 0 <= z < nsites(lay) && lay.sitek[z] < k + 1 implies 0 <= #[trigger] lay.res[z]
                    < is@.len() && at_code(is@, lay.res[z], resume_insns(*p, lay, lay.sitek[z])) by {
                    if lay.sitek[z] < k {
                        lemma_at_code_ext(before, t, lay.res[z], resume_insns(*p, lay, lay.sitek[z]));
                    } else {
                        assert(lay.sitek[z] == k);
                        assert(z == s as int);
                    }
                }
            }
        } else {
            assert forall|z: int| 0 <= z < nsites(lay) && lay.sitek[z] < k + 1 implies 0 <= #[trigger] lay.res[z]
                < is@.len() && at_code(is@, lay.res[z], resume_insns(*p, lay, lay.sitek[z])) by {
                if lay.sitek[z] == k {
                    assert(lay.site[k as int] == z);
                }
            }
        }
        k += 1;
    }
}

/// Code at `q` in a prefix of `b` is at `q` in `b`.
proof fn lemma_at_code_prefix(a: Seq<Insn>, b: Seq<Insn>, q: int, t: Seq<Insn>)
    requires
        at_code(a, q, t),
        a.len() <= b.len(),
        b.subrange(0, a.len() as int) == a,
    ensures
        at_code(b, q, t),
{
    assert forall|j: int| 0 <= j < t.len() implies #[trigger] b[q + j] == t[j] by {
        assert(b.subrange(0, a.len() as int)[q + j] == a[q + j]);
    }
}

/// The instructions of `p`'s code with its layout and class map: the
/// encoder's code for `p` (`btsim::bt_code_u`), each template built where the
/// layout places it. `None` for a program layer 1 does not encode.
/// What the layout `l` of `p` ([`emit_layout`]'s) gives the code built
/// with it: the sizes, every instruction one layer 1 encodes, the places
/// (`placed`), the sites both ways, the charges and the skip.
#[verifier::opaque]
pub(crate) open spec fn laid(p: Program<u8>, l: BtLayout) -> bool {
    let lay = l.lay();
    let n = p.insts@.len() as int;
    &&& l.sized(p)
    // BT-mark part 3: a layout with the mark's words is
    // `btsim::mark_lay`'s, its data past `B_LAST`.
    &&& l.mark ==> super::btsim::mark_lay(p, lay)
    // BT-link: the call link's word in a program with recursion.
    &&& l.rec == !crate::vm::spec::no_recurse(p)
    &&& p.captures <= super::btenc::MAX_CAPS && p.regs <= super::btenc::MAX_VARS
    &&& l.nslots == 2 * (p.captures + 1) && l.nregs == p.regs
    &&& l.cls@.len() == 256
    &&& l.bail ==> bail_map(l.cls@, l.ncl as int)
    &&& forall|u: int| 0 <= u < 256 ==> (#[trigger] l.cls@[u] as int) < l.ncl
    &&& l.data@.len() <= 0x1000 - 30
    &&& V0 + l.nslots + l.nregs + 1 + l.data@.len() <= 0x1000
    &&& d0(lay) + l.data@.len() <= 0x1000
    &&& l.skip@.len() == 0 || l.skip@.len() == l.ncl
    &&& skip_ok(p, lay)
    &&& forall|q: int| 0 <= q < n ==> #[trigger] inst_ok(p, lay, q)
    &&& placed(p, lay)
    &&& forall|s: int| 0 <= s < nsites(lay) ==> 0 <= #[trigger] lay.sitek[s] < n && lay.site[lay.sitek[s]] == s
    &&& forall|q: int|
        0 <= q < n ==> #[trigger] lay.site[q] == -1 || (0 <= lay.site[q] < nsites(lay) && lay.sitek[lay.site[q]] == q)
    &&& !falls(p, n - 1)
    &&& charges_ok(p, lay)
    &&& vec_ok(lay)
    &&& super::btsim::marks_ok(p, lay)
    &&& l.verbs ==> ctx_ok(p, lay.ctx) && l.skip@.len() == 0 && (p.utf ==> l.bail) && (l.bail ==> super::btsim::bail_nv(p))
    &&& !l.verbs ==> crate::vm::spec::plain(p) && super::btsim::lay_nc(p)
    // BT-napl's flag (`btsim::bt_code_u`).
    &&& l.napl ==> (l.lay().scs || crate::vm::spec_napl::napl_prog(p)) && (l.lay().scs ==> crate::vm::spec_scs::scs_u(p)) && crate::vm::spec_napl::napl_u(p)
    // BT-scs's flag (`btsim::bt_code_u`).
    &&& l.lay().scs ==> super::btscs::scs_adm(p, lay)
}

/// Without the bail class, a map that refines each test refines it but
/// for the bail class's units (there are none).
proof fn lemma_refines_b_none(p: &Program<u8>, cls: &Vec<u8>, ncl: u32)
    requires
        forall|k: int| 0 <= k < p.insts@.len() && #[trigger] tests_ok(*p, p.insts@[k]) ==> refines(*p, p.insts@[k], cls@),
    ensures
        forall|k: int|
            0 <= k < p.insts@.len() && #[trigger] tests_ok(*p, p.insts@[k]) ==> refines_b(*p, p.insts@[k], cls@, ncl as int, false),
{
    assert forall|k: int| 0 <= k < p.insts@.len() && #[trigger] tests_ok(*p, p.insts@[k]) implies refines_b(
        *p,
        p.insts@[k],
        cls@,
        ncl as int,
        false,
    ) by {
        assert(refines(*p, p.insts@[k], cls@));
    }
}

/// `cls` (of `ncl` classes) with every unit at or above 0x80 moved to a
/// class of its own, the last: the bail class (`btsim::bchk`). The other
/// units keep their classes, so the map still refines each test but for
/// the bail class's units.
#[cfg_attr(not(verus_keep_ghost), allow(unused_variables))]
fn bail_classes(p: &Program<u8>, cls: &Vec<u8>, ncl: u32) -> (r: (Vec<u8>, u32))
    requires
        cls@.len() == 256,
        1 <= ncl < 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] cls@[u] as int) < ncl,
        forall|k: int| 0 <= k < p.insts@.len() && #[trigger] tests_ok(*p, p.insts@[k]) ==> refines(*p, p.insts@[k], cls@),
    ensures
        r.1 == ncl + 1,
        r.0@.len() == 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] r.0@[u] as int) < r.1,
        bail_map(r.0@, r.1 as int),
        forall|k: int|
            0 <= k < p.insts@.len() && #[trigger] tests_ok(*p, p.insts@[k]) ==> refines_b(*p, p.insts@[k], r.0@, r.1 as int, true),
{
    let mut out: Vec<u8> = Vec::with_capacity(256);
    let mut u: usize = 0;
    while u < 256
        invariant
            cls@.len() == 256,
            1 <= ncl < 256,
            u <= 256,
            out@.len() == u,
            forall|w: int| 0 <= w < 256 ==> (#[trigger] cls@[w] as int) < ncl,
            forall|v: int| 0 <= v < u ==> #[trigger] out@[v] == if v >= 0x80 { ncl as u8 } else { cls@[v] },
        decreases 256 - u,
    {
        out.push(if u >= 0x80 { ncl as u8 } else { cls[u] });
        u += 1;
    }
    proof {
        assert forall|k: int| 0 <= k < p.insts@.len() && #[trigger] tests_ok(*p, p.insts@[k]) implies refines_b(
            *p,
            p.insts@[k],
            out@,
            (ncl + 1) as int,
            true,
        ) by {
            let inst = p.insts@[k];
            assert(refines(*p, inst, cls@));
            assert forall|j: int, a: int, b: int|
                #![trigger unit_ok(*p, inst, j, a), unit_ok(*p, inst, j, b)]
                0 <= j < item_units(*p, inst) && 0 <= a < 256 && 0 <= b < 256 && out@[a] == out@[b] && !(true
                    && out@[a] as int == (ncl + 1) as int - 1) implies unit_ok(*p, inst, j, a) == unit_ok(*p, inst, j, b) by {
                assert(a < 0x80 && b < 0x80);
                assert(cls@[a] == cls@[b]);
            }
        }
    }
    (out, ncl + 1)
}

/// The layout of `p` and its class map: `None` for a program layer 1
/// does not encode. `ctx` is the context map for a program with a verb
/// (`btscope::ctx_given`), which the layout keeps.
fn emit_layout(p: &Program<u8>, ctx: Vec<i64>) -> (r: Option<(BtLayout, Vec<u8>, u32)>)
    requires
        super::btwide::wf_ranges_w(p),
        super::btscope::ctx_given(*p, ctx@),
    ensures
        r matches Some((l, cls, ncl)) ==> laid(*p, l) && l.cls@ == cls@ && l.cls@.len() == 256 && l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS
            && nv(l.lay()) <= super::btenc::MAX_VARS && (l.mark ==> super::btsim::mark_lay(*p, l.lay()))
            && l.data@.len() <= 0x1000 - 30 && d0(l.lay()) + l.data@.len() <= 0x1000
            && super::btsim::fold_is(*p, l.lay()),
{
    let (cls, ncl) = match class_map(p) {
        Some(x) => x,
        None => return None,
    };
    // A UTF program's map gets the bail class when it has room for it.
    let bail = p.utf && ncl < 256;
    let (cls, ncl) = if bail {
        bail_classes(p, &cls, ncl)
    } else {
        proof {
            lemma_refines_b_none(p, &cls, ncl);
        }
        (cls, ncl)
    };
    let mut l = match layout_e(p, &cls, ncl, bail, ctx) {
        Some(l) => l,
        None => return None,
    };
    let ghost lay0 = l.lay();
    if !place_x(p, &mut l) {
        return None;
    }
    let ghost lay = l.lay();
    assert(lay.skip == lay0.skip && lay.cls == lay0.cls && lay.ncl == lay0.ncl && lay.ctx == lay0.ctx);
    proof {
        super::btvalidate::lemma_vec_ok_same(lay0, lay);
        // BT-scs: the backtrack routine after the last template.
        if lay.scs {
            super::btscs::lemma_scs_adm0_same(*p, lay0, lay);
            super::btscs::lemma_scs_adm_of(*p, lay);
        }
    }
    assert(placed(*p, lay));
    proof {
        lemma_sites_lay(*p, &l);
        assert(inst_ok(*p, lay, p.insts@.len() - 1));
        lemma_no_fall(*p, lay);
    }
    proof {
        reveal(charges_ok);
        assert(lay.chg == lay0.chg && lay.pre == lay0.pre);
        assert(charges_ok(*p, lay));
    }
    proof {
        reveal(super::btsim::lay_nc);
        crate::vm::spec_nl::lemma_nl_free(*p);
        reveal(laid);
    }
    Some((l, cls, ncl))
}

/// The code `is` built with the layout `l` of `p` ([`laid`]) is the
/// encoder's code for `p` (`btsim::bt_code_u`): the prologue, each template,
/// the backtrack routine and each resume template at its place, and the
/// code no longer than [`res_at`] of the whole program.
proof fn lemma_code_u(is: Seq<Insn>, p: Program<u8>, l: BtLayout)
    requires
        laid(p, l),
        at_code(is, 0, prologue_insns(l.lay())),
        0 <= l.lay().back < is.len(),
        at_code(is, l.lay().back, back_insns(l.lay())),
        is.len() == res_at(p, l.lay(), p.insts@.len() as int),
        forall|q: int|
            0 <= q < p.insts@.len() ==> 0 <= #[trigger] l.lay().heads[q] < is.len() && at_code(is, l.lay().heads[q], tmpl(p, l.lay(), q)),
        forall|s: int|
            0 <= s < nsites(l.lay()) ==> 0 <= #[trigger] l.lay().res[s] < is.len() && at_code(
                is,
                l.lay().res[s],
                resume_insns(p, l.lay(), l.lay().sitek[s]),
            ),
    ensures
        bt_code_u(is, p, l.lay()),
{
    reveal(laid);
    reveal(super::btsim::lay_nc);
    let lay = l.lay();
    assert forall|j: int| 0 <= j < lay.data.len() implies 0 <= #[trigger] lay.data[j] < 0x1_0000_0000_0000_0000 by {
        assert(lay.data[j] == l.data@[j] as int);
    }
    assert forall|u: int| 0 <= u < 256 implies (#[trigger] lay.cls[u] as int) < lay.ncl by {
        assert(lay.cls[u] == l.cls@[u]);
    }
    assert(is.len() <= MAX_WORDS);
}

/// The prologue, each instruction's template at its head and the
/// backtrack routine, with the layout `l` of `p`.
fn emit_front(p: &Program<u8>, l: &BtLayout) -> (is: Ops)
    requires
        laid(*p, *l),
    ensures
        is.low(),
        is@[0] == Insn::Bti,
        at_code(is@, 0, prologue_insns(l.lay())),
        lowered(is@, cx(l.lay())),
        0 <= l.lay().back < is@.len(),
        at_code(is@, l.lay().back, back_insns(l.lay())),
        is@.len() == res_at(*p, l.lay(), 0),
        forall|q: int|
            0 <= q < p.insts@.len() ==> 0 <= #[trigger] l.lay().heads[q] <= l.lay().back && at_code(
                is@,
                l.lay().heads[q],
                tmpl(*p, l.lay(), q),
            ),
{
    // BT-scs-u part b: `btscs::own_s` (open, no longer `!l.bail`) is
    // not this proof's; folded, for its headroom.
    hide(super::btscs::own_s);
    reveal(laid);
    let ghost lay = l.lay();
    // The prologue: the entry, the exits, the calls and the heap.
    let mut is: Ops = Ops::new();
    is.push(Op::Entry);
    is.push(b_to_x(1, entry_x(l)));
    is.push(Op::SetW { t: 0, imm: 0 });
    is.push(Op::Ret);
    is.push(Op::SetW { t: 0, imm: 2 });
    is.push(Op::Ret);
    is.push(Op::SetW { t: 0, imm: 3 });
    is.push(Op::Ret);
    is.push(pro_calls_x(l));
    is.push(Op::LoadBlk { t: 13, k: 1 });
    assert(is@ =~= prologue_insns(lay));
    assert(prologue_insns(lay)[0] == Insn::Bti);
    emit_tmpls(p, l, &mut is);
    // The backtrack routine.
    let ghost before = is@;
    back_b(&mut is, l);
    proof {
        let t = back_insns(lay);
        lemma_back(lay);
        lemma_cat(before, t, cx(lay));
        lemma_at_code_ext(before, t, 0, prologue_insns(lay));
        lemma_at_code_cat(before, t);
        assert forall|q: int| 0 <= q < p.insts@.len() implies 0 <= #[trigger] lay.heads[q] <= lay.back && at_code(
            is@,
            lay.heads[q],
            tmpl(*p, lay, q),
        ) by {
            lemma_at_code_ext(before, t, lay.heads[q], tmpl(*p, lay, q));
        }
        lemma_back_len(lay);
        if lay.skip.len() > 0 {
            super::btskip::lemma_skip_len(0, lay);
        }
        assert(back_len(lay) >= 26);
        assert(is@[0int + 0int] == prologue_insns(lay)[0]);
    }
    is
}

/// The instructions of `p`'s code with the layout `l`: the encoder's
/// code for `p` (`btsim::bt_code_u`), each template built where the layout
/// places it.
fn emit_insns(p: &Program<u8>, l: &BtLayout) -> (is: Ops)
    requires
        laid(*p, *l),
    ensures
        is.low(),
        is@[0] == Insn::Bti,
        bt_code_u(is@, *p, l.lay()),
        lowered(is@, cx(l.lay())),
        0 <= l.lay().back < is@.len(),
        is@.len() == res_at(*p, l.lay(), p.insts@.len() as int),
{
    let ghost lay = l.lay();
    let mut is = emit_front(p, l);
    let ghost upto = is@;
    emit_resumes(p, l, &mut is);
    proof {
        lemma_at_code_prefix(upto, is@, 0, prologue_insns(lay));
        lemma_at_code_prefix(upto, is@, lay.back, back_insns(lay));
        assert forall|q: int| 0 <= q < p.insts@.len() implies 0 <= #[trigger] lay.heads[q] < is@.len() && at_code(
            is@,
            lay.heads[q],
            tmpl(*p, lay, q),
        ) by {
            lemma_at_code_prefix(upto, is@, lay.heads[q], tmpl(*p, lay, q));
        }
        lemma_code_u(is@, *p, *l);
        assert(is@[0] == upto[0]);
    }
    is
}

/// The resume templates start where `btcert` counts them from: past the
/// backtrack routine and the resumes before, in instruction order
/// ([`res_at`] by the templates' closed-form lengths, `btcert::res_end`
/// by their words).
proof fn lemma_res_end(p: Program<u8>, l: BtLay, k: int)
    requires
        0 <= l.nslots,
        0 <= l.nregs,
        0 <= l.ncl,
    ensures
        res_at(p, l, k) == res_end(p, l, k),
    decreases k,
{
    if k <= 0 {
        lemma_back_len(l);
    } else {
        lemma_res_end(p, l, k - 1);
        if l.site[k - 1] != -1 {
            lemma_resume_len(p, l, k - 1);
        }
    }
}

/// What x86-64's lowering is proved for ([`xkinds_bt`]), of the builders'
/// operations `g` relinked: each of a kind x86-64 lowers and the landing
/// pad first only (`op::Ops::low`), each branch inside the certified code,
/// which starts with the landing pad.
proof fn lemma_emit_kinds(g: Seq<Op>, is: Seq<Insn>, ws: Seq<u32>, fs: Seq<Facts>, sh: Shape)
    requires
        forall|q: int| 0 <= q < g.len() ==> xkind(#[trigger] g[q]),
        forall|q: int| 1 <= q < g.len() ==> !(#[trigger] g[q] is Entry),
        link::codes(g, is),
        cert_bt(ws, is, fs, sh),
        aflags_ok(is),
        is[0] == Insn::Bti,
        link::relink(g).len() == g.len(),
    ensures
        xkinds_bt(link::relink(g)),
{
    lemma_relink_kinds(g);
    lemma_relink_entry(g);
    link::lemma_relink_into_bt(g, is, ws, fs, sh);
}

/// The operations x86-64's backtracking theorems are proved for
/// (`op::x64::xbt::x64_code_bt` and the rest of
/// `op::x64::xbtn::x64_bt_ops`), of the relinked operations placed as
/// the profile's words: each of the profile (`op::bt::nbt_code`), of a
/// kind x86-64 lowers, at most `MAX_WORDS` words placed, and the landing
/// pad first (`op::x64::xbtn::x64_bt_ops`).
proof fn lemma_emit_x64(os: Seq<Op>, ws: Seq<u32>)
    requires
        xkinds_bt(os),
        nwf_code(os),
        nflags_ok(os),
        words_bt(ws, a64_placed(os)),
        ws.len() <= 0x3_FFFF,
        ws.len() >= 1,
        a64_placed(os)[0] == Insn::Bti,
    ensures
        x64_bt_ops(os),
{
    super::op::bt::lemma_nbt_placed(ws, os);
    super::op::x64::xbt::lemma_x64_code_of_bt(os);
    super::op::x64::lemma_x64_first(os);
}

/// The code for `p` and its layout: the words are certified and are the
/// encoder's code for `p` with that layout ([`bt_program_code`]), and
/// they carry no value of the pattern's but class indices, site ids,
/// statuses, a lookbehind's length, below 0x1000, in its `SubImm`
/// (JS7, `btlowered::words_lowered`, `btlowered::lemma_look1`), and a
/// wide caseless item's member units, one byte from 0x80 to 0xFF a
/// `cmp w9` (`templates::wide_unit`, BT-wide, #1825). The words
/// are the encoded placed code (`op::a64_placed`) of the operations the
/// builders made
/// (`op::Ops::ops`), relinked (the ghost, `op::link::relink`), which are
/// `op::nwf_code` and keep the flags rule: `op::bt::nbt_ran`'s premise,
/// so `op::bt`'s theorems hold of them.
/// `None` for a program layer 1 does not encode. A UTF program it is
/// given has only the lookarounds `vm::bt::utf_looks` admits
/// (`vm::bt::bt_covered` ensures it), and none without the bail class
/// (checked here), which [`bt_program_code`] states and the code does not
/// show.
#[verifier::spinoff_prover]
pub(crate) fn emit(p: &Program<u8>, ctx: Vec<i64>) -> (r: Option<(BtCode, BtLayout, Ghost<Seq<Op>>, Ops)>)
    requires
        super::btwide::wf_ranges_w(p),
        super::btvalidate::utf_looks(*p),
        super::btscope::ctx_given(*p, ctx@),
    ensures
        r matches Some((c, l, os, is)) ==> os@ == link::relink(is.ops()) && is@ == a64_placed(os@) && aflags_ok(is@)
            && lowered(is@, Ctx { classes: c.nclasses as int, sites: c.nsites as int }),
        r matches Some((c, l, os, _)) ==> bt_program_code(c.words@, *p, c.shape, l) && c.classes@ == l.cls@ && l.cls@.len() == 256
            && c.vlo == l.vlo && c.vspan == l.vspan && c.vlo2 == l.vlo2 && c.vspan2 == l.vspan2
            && l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS && nv(l.lay()) <= super::btenc::MAX_VARS
            && (l.mark ==> super::btsim::mark_lay(*p, l.lay())) && l.data@.len() <= 0x1000
            && c.shape.fw as int == 4 + nv(l.lay()) && c.shape.bw as int == d0(l.lay()) + l.data@.len() && c.shape.slo == B_END
            && c.shape.shi as int == d0(l.lay()) && c.words@.len() <= 0x3_FFFF
            && words_lowered(c.words@, Ctx { classes: c.nclasses as int, sites: c.nsites as int })
            && nwf_code(os@) && words_bt(c.words@, a64_placed(os@)) && nflags_ok(os@) && regs::file_code(os@, regs::File::Bt)
            && bt_program_insns(c.words@, a64_placed(os@), *p, c.shape, l) && xkinds_bt(os@)
            && x64_bt_ops(os@) && super::btsim::fold_is(*p, l.lay()),
{
    let (l, cls, _) = match emit_layout(p, ctx) {
        Some(x) => x,
        None => return None,
    };
    if !l.bail && !super::btvalidate::utf_unlooked_x(p) {
        return None;
    }
    let is = emit_insns(p, &l);
    let ghost lay = l.lay();
    let ns = l.sitek.len();
    let nv = nv_x(&l);
    // BT-scs: a layout that narrows the view holds the whole length in x12.
    let x12 = super::btscs::scs_flag(&l);
    // BT-mark part 3: the data, and the stores' range, end past `B_LAST`
    // in a layout with the mark's words (`btsim::d0`).
    // BT-link: and past the call link's word in a program with recursion.
    let d0m = if l.mark {
        V0 + nv + 1
    } else {
        V0 + nv
    };
    let d0w = if l.rec {
        d0m + 1
    } else {
        d0m
    };
    assert(d0w as int == d0(lay));
    let sh = Shape { fw: 4 + nv, bw: d0w + l.data.len() as u32, slo: B_END, shi: d0w, x12 };
    // The certificate (JS1, JS2), proved: `btcert::bt_facts` certify the
    // code the layout places exactly.
    proof {
        reveal(laid);
        lemma_res_end(*p, lay, p.insts@.len() as int);
        assert(bt_exact(is@, *p, lay)) by {
            assert forall|k: int| 0 <= k < p.insts@.len() && lay.site[k] != -1 implies #[trigger] lay.res[lay.site[k]]
                == res_end(*p, lay, k) by {
                lemma_res_end(*p, lay, k);
            }
        }
        lemma_bt_cert(is@, *p, lay, sh);
    }
    let ghost fs = bt_facts(is@, *p, lay, sh);
    // The words.
    let ws = is.words();
    let ghost os = link::relink(is.ops());
    proof {
        assert(is@.len() > 0);
        lemma_bt_cert(is@, *p, lay, sh);
        if lay.scs {
            // BT-scs: x12's edges (`btcheck::x12_ok`).
            super::btscs::lemma_bt_x12(is@, *p, lay, sh);
        }
        assert(cert_bt(ws@, is@, fs, sh)) by {
            assert forall|pc: int| 0 <= pc < ws@.len() implies wf_bt(#[trigger] is@[pc]) && enc(is@[pc]) == ws@[pc] by {}
            assert forall|pc: int| 0 <= pc < ws@.len() implies ok_bt(#[trigger] fs[pc], is@[pc], sh) by {}
            assert forall|pc: int| 0 <= pc < ws@.len() implies #[trigger] succ_bt(is@, fs, sh, pc) by {
                assert(ok_bt(bt_facts(is@, *p, lay, sh)[pc], is@[pc], sh));
            }
        }
        lemma_make_bt_program_code(ws@, is@, fs, *p, sh, l);
        assert(lowered(is@, Ctx { classes: l.ncl as int, sites: ns as u32 as int }));
        // The flags rule (rule 5), proved of the code the layout places.
        flags::lemma_bt_flags(is@, *p, lay);
        // The code is the operations', relinked and placed.
        is.lemma_ops();
        assert forall|pc: int| 0 <= pc < is@.len() implies super::check::wf(#[trigger] is@[pc]) || wf_bt(is@[pc]) by {}
        link::lemma_relink(is.ops(), is@);
        regs::lemma_placed_file(os, is@, regs::File::Bt);
        assert(words_bt(ws@, a64_placed(os)));
        is.lemma_low();
        lemma_emit_kinds(is.ops(), is@, ws@, fs, sh);
        lemma_emit_x64(os, ws@);
    }
    let code = BtCode {
        words: ws,
        shape: sh,
        classes: cls,
        nclasses: l.ncl,
        nsites: ns as u32,
        data: l.data.clone(),
        slots: l.nslots,
        regs: l.nregs,
        bail: l.bail,
        vlo: l.vlo,
        vspan: l.vspan,
        vlo2: l.vlo2,
        vspan2: l.vspan2,
        fold: l.fold.clone(),
    };
    Some((code, l, Ghost(os), is))
}

/// [`emit`], and the x86-64 bytes of the same operations
/// (`op::x64::xbytes`, by `op::x64::xemit::emit_x64_bt`): the bytes
/// `op::x64::xbtn::lemma_x64_bt_native` is about, for operations meeting
/// every premise it names (`op::x64::xbtn::x64_bt_ops`, the placed words
/// `btvalidate::bt_program_insns` for `p`), with JS7 over them
/// (`templates::xlowered_bt`: every field the pattern can reach is one
/// `templates::xfrom_program_bt` admits): `op::x64::xbtn::x64_bt_program_code`.
/// `None` as [`emit`] says, or when memory for the bytes cannot be had.
#[verifier::spinoff_prover]
pub(crate) fn encode_x64(p: &Program<u8>, ctx: Vec<i64>) -> (r: Option<(BtCode, BtLayout, Vec<u8>)>)
    requires
        super::btwide::wf_ranges_w(p),
        super::btvalidate::utf_looks(*p),
        super::btscope::ctx_given(*p, ctx@),
    ensures
        r matches Some((c, l, xb)) ==> bt_program_code(c.words@, *p, c.shape, l) && c.classes@ == l.cls@
            && l.cls@.len() == 256 && c.vlo == l.vlo && c.vspan == l.vspan && c.vlo2 == l.vlo2 && c.vspan2 == l.vspan2
            && l.nslots + l.nregs + 1 <= super::btenc::MAX_VARS && nv(l.lay()) <= super::btenc::MAX_VARS
            && (l.mark ==> super::btsim::mark_lay(*p, l.lay())) && l.data@.len() <= 0x1000
            && c.shape.fw as int == 4 + nv(l.lay()) && c.shape.bw as int == d0(l.lay()) + l.data@.len() && c.shape.slo == B_END
            && c.shape.shi as int == d0(l.lay()) && c.words@.len() <= 0x3_FFFF
            && words_lowered(c.words@, Ctx { classes: c.nclasses as int, sites: c.nsites as int })
            && super::op::x64::xbtn::x64_bt_program_code(
                xb@,
                *p,
                c.shape,
                l,
                Ctx { classes: c.nclasses as int, sites: c.nsites as int },
            ) && super::btsim::fold_is(*p, l.lay()),
{
    let (code, l, Ghost(os), is) = match emit(p, ctx) {
        Some(x) => x,
        None => return None,
    };
    let ghost ctx = Ctx { classes: code.nclasses as int, sites: code.nsites as int };
    proof {
        super::btvalidate::lemma_bt_program_insns(code.words@, is@, *p, code.shape, l);
        let fs = choose|fs: Seq<Facts>| cert_bt(code.words@, is@, fs, code.shape);
        super::templates::lemma_x64_lowered_bt(os, ctx, code.words@, fs, code.shape);
    }
    let xb = match super::op::x64::xemit::emit_x64_bt(&is) {
        Some(b) => b,
        None => return None,
    };
    proof {
        super::op::x64::xbtn::lemma_x64_bt_program_code(xb@, *p, code.shape, l, ctx, os, code.words@);
    }
    Some((code, l, xb))
}

} // verus!

/// For tests: whether the one forward pass's facts certify `ws` decoded
/// (what [`emit`] checks of its code).
#[cfg(test)]
pub(crate) fn certifies(ws: &[u32], sh: Shape, heads: &Vec<usize>) -> bool {
    let Some(is) = super::btcheck::decode_words_bt(ws) else {
        return false;
    };
    if !super::btcheck::shape_ok_exec(sh) || is.len() > MAX_WORDS {
        return false;
    }
    let fs = pinned_facts_bt(&is, sh, heads);
    cert_local_bt(ws, &is, &fs, sh)
}
