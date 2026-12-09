//! Native code for the recursion conditions (BT-cond-R, #1794,
//! verus/theorems/JIT1-bt-cond-r.md): a
//! conditional group whose condition is `(?(R)`, `(?(Rn)` or
//! `(?(R&name)` steps as the VM spec's state-model run does
//! (`vm::spec::cond_next_r`, VS-cond-R, verus/theorems/VS4i-cond-r.md):
//! past the `Cond` where `spec::cond_r_holds` holds over the innermost
//! open call (`spec::rec_open`), at its "no" branch where it does not.
//!
//! - The template (`btsim::condr_insns`, opaque, `btsim::lemma_condr_len`;
//!   BT-link S4, #2255, verus/theorems/JIT-BT-link.md): the call link's
//!   load (`btrecurse::link_insns`, as a `GroupEnd`'s since S3) finds the
//!   innermost open call's frame in one load, with no open call to the
//!   "no" branch's head; a compare over the sites of the calls that make
//!   the condition hold (`btsim::condr_calls`, `btsim::ctree_insns`)
//!   picks the branch. No scan of the stack and no repush.
//! - Its builder here ([`condr_b`]), proved to append the template.
//!
//! - Its proofs: JS3' ([`lemma_condr_step`], which `btcond::lemma_body_cond`
//!   returns for a recursion condition), JS1 and JS2 ([`condr_f`],
//!   [`lemma_condr_cert`], from `btcert::lemma_body_cond`) and JS7
//!   ([`lemma_condr_lowered`], from `btlowered`); the flags rule is
//!   `btemit::flags::lemma_condr_flags`.
//!
//! `btsim::body_insns`/`inst_ok` and btvalidate's lengths, checks and
//! builder take the template; `vm::bt::bt_scan` takes the recursion
//! conditions outside UTF mode in a program with recursion.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btcert::{at_f, bd, hd, lctx, lemma_at_f_split, lemma_br, lok, same};
#[cfg(verus_keep_ghost)]
use super::btcheck::{Facts, Shape};
#[cfg(verus_keep_ghost)]
use super::btlowered::{cx, lemma_cat, lowered};
#[cfg(verus_keep_ghost)]
use super::btnative::{
    Nx, Way, at_body, at_head, frame_enc, fw_l, lemma_moved_vars, pend, run_t, way_ok,
};
#[cfg(verus_keep_ghost)]
use super::btreccert::{gc, link_f};
#[cfg(verus_keep_ghost)]
use super::btrecurse::link_insns;
#[cfg(verus_keep_ghost)]
use super::btrun::{lemma_at, lemma_s_bc, lemma_s_cmp9, lemma_then, place, regs_ok};
#[cfg(verus_keep_ghost)]
use super::btsim::{BMem, Bm, bail_pc, blink, bt_code, exec_b, inst_ok};
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BtLay, b_to, bc, calls_list, condr_calls, condr_insns, condr_len, condr_ok, ctree_insns,
    lemma_ctree_len, nsites,
};
use super::btvalidate::{BtLayout, b_to_x, bc_x};
use super::check::Cond;
#[cfg(verus_keep_ghost)]
use super::check::Insn;
#[cfg(verus_keep_ghost)]
use super::op::a64;
use super::op::{Op, Ops};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
use crate::vm::prog::{Condition, Inst, Program};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    AttemptView, ChoiceC, Config, calls_c, cond_next_r, cond_r_inst, lemma_rec_open, moved,
    rec_open, vm_run_cs,
};

verus! {

/// [`calls_list`] from `i` lists calls, each in the program.
proof fn lemma_calls_list(p: Program<u8>, gs: Seq<u32>, i: int)
    requires
        0 <= i,
    ensures
        forall|t: int|
            0 <= t < calls_list(p, gs, i).len() ==> 0 <= #[trigger] calls_list(p, gs, i)[t] < p.insts@.len()
                && p.insts@[calls_list(p, gs, i)[t]] is Recurse,
    decreases gs.len() - i,
{
    if i < gs.len() {
        lemma_calls_list(p, gs, i + 1);
        super::btrecurse::lemma_calls_into(p, gs[i], 0);
        let a = super::btrecurse::calls_into(p, gs[i], 0);
        let b = calls_list(p, gs, i + 1);
        assert(calls_list(p, gs, i) == a + b);
        assert forall|t: int| 0 <= t < calls_list(p, gs, i).len() implies 0 <= #[trigger] calls_list(p, gs, i)[t]
            < p.insts@.len() && p.insts@[calls_list(p, gs, i)[t]] is Recurse by {
            if t < a.len() {
                assert(calls_list(p, gs, i)[t] == a[t]);
            } else {
                assert(calls_list(p, gs, i)[t] == b[t - a.len()]);
            }
        }
    }
}

/// [`condr_calls`] lists calls, each in the program.
proof fn lemma_condr_calls(p: Program<u8>, cond: Condition)
    ensures
        forall|t: int|
            0 <= t < condr_calls(p, cond).len() ==> 0 <= #[trigger] condr_calls(p, cond)[t] < p.insts@.len()
                && p.insts@[condr_calls(p, cond)[t]] is Recurse,
{
    match cond {
        Condition::RecursionGroup(n) => super::btrecurse::lemma_calls_into(p, n, 0),
        Condition::RecursionList(i) => if (i as int) < p.lists@.len() {
            lemma_calls_list(p, p.lists@[i as int]@, 0);
        },
        _ => {},
    }
}

/// [`calls_list`] over `gs` from 0, each call below the program's
/// length.
fn calls_list_x(p: &Program<u8>, gs: &Vec<u32>) -> (r: Vec<usize>)
    requires
        p.insts@.len() <= 4096,
    ensures
        r@.len() == calls_list(*p, gs@, 0).len(),
        forall|i: int| 0 <= i < r@.len() ==> #[trigger] r@[i] as int == calls_list(*p, gs@, 0)[i],
        forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i] as int) < p.insts@.len(),
{
    let mut v: Vec<usize> = Vec::new();
    let mut j = 0;
    while j < gs.len()
        invariant
            p.insts@.len() <= 4096,
            j <= gs@.len(),
            v@.len() + calls_list(*p, gs@, j as int).len() == calls_list(*p, gs@, 0).len(),
            forall|i: int| 0 <= i < v@.len() ==> #[trigger] v@[i] as int == calls_list(*p, gs@, 0)[i],
            forall|i: int| 0 <= i < v@.len() ==> (#[trigger] v@[i] as int) < p.insts@.len(),
            forall|i: int|
                0 <= i < calls_list(*p, gs@, j as int).len() ==> #[trigger] calls_list(*p, gs@, j as int)[i]
                    == calls_list(*p, gs@, 0)[v@.len() + i],
        decreases gs@.len() - j,
    {
        let ghost before = v@;
        let ghost cj = calls_list(*p, gs@, j as int);
        let ghost ci = super::btrecurse::calls_into(*p, gs@[j as int], 0);
        let ghost cn = calls_list(*p, gs@, j + 1);
        assert(cj == ci + cn);
        let cs = super::btrecurse::calls_into_x(p, gs[j]);
        let mut i = 0;
        while i < cs.len()
            invariant
                p.insts@.len() <= 4096,
                j < gs@.len(),
                cj == ci + cn,
                cj == calls_list(*p, gs@, j as int),
                cs@.len() == ci.len(),
                forall|t: int| 0 <= t < cs@.len() ==> #[trigger] cs@[t] as int == ci[t],
                forall|t: int| 0 <= t < cs@.len() ==> (#[trigger] cs@[t] as int) < p.insts@.len(),
                i <= cs@.len(),
                v@.len() == before.len() + i,
                before.len() + cj.len() == calls_list(*p, gs@, 0).len(),
                forall|t: int| 0 <= t < v@.len() ==> #[trigger] v@[t] as int == calls_list(*p, gs@, 0)[t],
                forall|t: int| 0 <= t < v@.len() ==> (#[trigger] v@[t] as int) < p.insts@.len(),
                forall|t: int| 0 <= t < cj.len() ==> #[trigger] cj[t] == calls_list(*p, gs@, 0)[before.len() + t],
            decreases cs@.len() - i,
        {
            assert(cj[i as int] == ci[i as int]);
            assert(cj[i as int] == calls_list(*p, gs@, 0)[before.len() + i]);
            v.push(cs[i]);
            i += 1;
        }
        assert forall|t: int| 0 <= t < cn.len() implies #[trigger] cn[t] == calls_list(*p, gs@, 0)[v@.len() + t] by {
            assert(cj[ci.len() + t] == cn[t]);
        }
        j += 1;
    }
    v
}

/// [`condr_calls`] of `cond`, each call below the program's length.
pub(crate) fn condr_calls_x(p: &Program<u8>, cond: Condition) -> (r: Vec<usize>)
    requires
        p.insts@.len() <= 4096,
    ensures
        r@.len() == condr_calls(*p, cond).len(),
        forall|i: int| 0 <= i < r@.len() ==> #[trigger] r@[i] as int == condr_calls(*p, cond)[i],
        forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i] as int) < p.insts@.len(),
{
    match cond {
        Condition::RecursionGroup(n) => super::btrecurse::calls_into_x(p, n),
        Condition::RecursionList(i) => {
            if (i as usize) < p.lists.len() {
                calls_list_x(p, &p.lists[i as usize])
            } else {
                Vec::new()
            }
        },
        _ => Vec::new(),
    }
}

/// Appends [`ctree_insns`] over the calls `cs` at `at`, to `yes`, to
/// `out`.
pub(crate) fn ctree_b(out: &mut Ops, l: &BtLayout, cs: &Vec<usize>, Ghost(csv): Ghost<Seq<int>>, at: usize, yes: usize)
    requires
        cs@.len() == csv.len() < 64,
        forall|i: int| 0 <= i < cs@.len() ==> #[trigger] cs@[i] as int == csv[i],
        forall|i: int| 0 <= i < csv.len() ==> 0 <= #[trigger] csv[i] < l.site@.len() && l.lay().site[csv[i]] >= 0,
        at < 0x0810_0000,
        yes < 0x0810_0000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + ctree_insns(l.lay(), csv, 0, at as int, yes as int),
{
    let ghost lay = l.lay();
    let ghost s = old(out)@;
    let mut j = 0;
    while j < cs.len()
        invariant
            out.low(),
            lay == l.lay(),
            cs@.len() == csv.len() < 64,
            forall|i: int| 0 <= i < cs@.len() ==> #[trigger] cs@[i] as int == csv[i],
            forall|i: int| 0 <= i < csv.len() ==> 0 <= #[trigger] csv[i] < l.site@.len() && lay.site[csv[i]] >= 0,
            j <= cs@.len(),
            at < 0x0810_0000,
            yes < 0x0810_0000,
            out@ + ctree_insns(lay, csv, j as int, at + 2 * j, yes as int) == s + ctree_insns(
                lay,
                csv,
                0,
                at as int,
                yes as int,
            ),
        decreases cs.len() - j,
    {
        let ghost before = out@;
        let c = cs[j];
        assert(c as int == csv[j as int]);
        assert(lay.site[c as int] >= 0);
        let sc = l.site[c];
        assert(lay.site[c as int] == if sc == u32::MAX { -1int } else { sc as int });
        let a = Op::CmpWImm { n: 9, imm: sc };
        let b = bc_x(at + 2 * j + 1, Cond::Eq, yes);
        out.push(a);
        out.push(b);
        assert(ctree_insns(lay, csv, j as int, at + 2 * j, yes as int) == seq![a64(a), a64(b)] + ctree_insns(
            lay,
            csv,
            j + 1,
            at + 2 * j + 2,
            yes as int,
        ));
        assert(before + ctree_insns(lay, csv, j as int, at + 2 * j, yes as int) =~= out@ + ctree_insns(
            lay,
            csv,
            j + 1,
            at + 2 * (j + 1),
            yes as int,
        ));
        j += 1;
    }
    assert(ctree_insns(lay, csv, j as int, at + 2 * j, yes as int) == Seq::<super::check::Insn>::empty());
    assert(out@ =~= s + ctree_insns(lay, csv, 0, at as int, yes as int));
}

/// [`condr_ok`], computed (for `btvalidate::inst_ok_x`).
pub(crate) fn condr_ok_x(p: &Program<u8>, l: &BtLayout, cond: Condition) -> (r: bool)
    requires
        l.sized(*p),
    ensures
        r == condr_ok(*p, l.lay(), cond),
{
    let kind = match cond {
        Condition::Recursion | Condition::RecursionGroup(_) => true,
        Condition::RecursionList(i) => (i as usize) < p.lists.len(),
        _ => false,
    };
    if !kind {
        return false;
    }
    if !super::btrecurse::has_rec_x(p) {
        return false;
    }
    // BT-link S4: the template reads the call link's word.
    if !l.rec {
        return false;
    }
    if !(l.c0 < l.e0 && l.e0 < l.m0 && (l.m0 as usize) <= l.sitek.len() && l.m0 <= 255) {
        return false;
    }
    let cs = condr_calls_x(p, cond);
    cs.len() < 64
}

/// Appends `btsim::condr_insns` for the recursion condition at `k` at `q`
/// to `out`: the call link's load (`btrecurse::link_b`), the compare
/// ([`ctree_b`]), its `b`.
pub(crate) fn condr_b(out: &mut Ops, p: &Program<u8>, l: &BtLayout, k: usize, q: usize)
    requires
        l.sized(*p),
        k < p.insts@.len(),
        p.insts@[k as int] is Cond,
        (p.insts@[k as int]->no as int) < p.insts@.len(),
        condr_ok(*p, l.lay(), p.insts@[k as int]->cond),
        forall|j: int| 0 <= j < p.insts@.len() && p.insts@[j] is Recurse ==> l.lay().site[j] >= 0,
        q < 0x0800_0010,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + condr_insns(*p, l.lay(), k as int, q as int),
{
    let ghost lay = l.lay();
    let ghost start = old(out)@;
    let (cond, no) = match p.insts[k] {
        Inst::Cond { cond, no } => (cond, no),
        _ => {
            proof {
                assert(false);
            }
            return;
        },
    };
    assert(lay.heads[no as int] == l.heads@[no as int] as int);
    let cs = condr_calls_x(p, cond);
    let ghost csv = condr_calls(*p, cond);
    let m = cs.len();
    let nh = l.heads[no as usize];
    let yes = q + 12 + 2 * m;
    super::btrecurse::link_b(out, l, q, nh);
    proof {
        lemma_condr_calls(*p, cond);
        assert forall|i: int| 0 <= i < csv.len() implies 0 <= #[trigger] csv[i] < l.site@.len() && lay.site[csv[i]]
            >= 0 by {
            assert(p.insts@[csv[i]] is Recurse);
        }
    }
    ctree_b(out, l, &cs, Ghost(csv), q + 11, yes);
    let to = if matches!(cond, Condition::Recursion) { yes } else { nh };
    out.push(b_to_x(q + 11 + 2 * m, to));
    proof {
        reveal(condr_insns);
    }
    assert(out@ =~= start + condr_insns(*p, lay, k as int, q as int));
}

// ---- JS3' (the run's pieces) ----

/// The compare over `cs[i..]` at `at` ([`ctree_insns`]) runs to `yes`
/// at the first call whose site is x9, else past its words, the
/// registers kept.
pub(crate) proof fn lemma_rctree(
    is: Seq<Insn>,
    c: Bm,
    mem: BMem,
    l: BtLay,
    cs: Seq<int>,
    i: int,
    at: int,
    yes: int,
) -> (r: (nat, Bm, int))
    requires
        at_code(is, at, ctree_insns(l, cs, i, at, yes)),
        c.m.pc == at,
        0 <= i <= cs.len(),
        place(at),
        place(at + 2 * (cs.len() - i)),
        place(yes),
        regs_ok(c.m),
        c.m.x[9] < 256,
        forall|t: int| 0 <= t < cs.len() ==> 0 <= #[trigger] l.site[cs[t]] < 256,
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.blk == c.blk && r.1.fr == c.fr && r.1.m.x == c.m.x,
        regs_ok(r.1.m),
        i <= r.2 <= cs.len(),
        forall|t: int| i <= t < r.2 ==> #[trigger] l.site[cs[t]] != c.m.x[9],
        r.2 == cs.len() ==> r.1.m.pc == at + 2 * (cs.len() - i),
        r.2 < cs.len() ==> l.site[cs[r.2]] == c.m.x[9] && r.1.m.pc == yes,
    decreases cs.len() - i,
{
    if i == cs.len() {
        assert(exec_b(is, c, mem, 0) == Some(c));
        return (0, c, i);
    }
    let ts = ctree_insns(l, cs, i, at, yes);
    lemma_ctree_len(l, cs, i + 1, at + 2, yes);
    lemma_at(is, at, ts, 0);
    lemma_s_cmp9(is, c, mem, l.site[cs[i]] as u32);
    let c1 = exec_b(is, c, mem, 1)->0;
    lemma_at(is, at, ts, 1);
    lemma_s_bc(is, c1, mem, Cond::Eq, yes);
    let c2 = exec_b(is, c1, mem, 1)->0;
    lemma_then(is, c, c1, c2, mem, 1, 1);
    if l.site[cs[i]] == c.m.x[9] {
        assert(c2.m.pc == yes);
        return (2, c2, i);
    }
    let h = seq![Insn::CmpImm { n: 9, imm: l.site[cs[i]] as u32 }, bc(at + 1, Cond::Eq, yes)];
    let tl = ctree_insns(l, cs, i + 1, at + 2, yes);
    assert(ts == h + tl);
    lemma_at_code_split(is, at, h, tl);
    let r = lemma_rctree(is, c2, mem, l, cs, i + 1, at + 2, yes);
    lemma_then(is, c, c2, r.1, mem, 2, r.0);
    (2 + r.0, r.1, r.2)
}

/// Each call [`calls_list`] from `i` lists is into one of `gs[i..]`.
proof fn lemma_calls_list_in(p: Program<u8>, gs: Seq<u32>, i: int, t: int)
    requires
        0 <= i,
        0 <= t < calls_list(p, gs, i).len(),
    ensures
        p.insts@[calls_list(p, gs, i)[t]] is Recurse,
        exists|u: int| i <= u < gs.len() && #[trigger] gs[u] == p.insts@[calls_list(p, gs, i)[t]]->Recurse_group,
    decreases gs.len() - i,
{
    let a = super::btrecurse::calls_into(p, gs[i], 0);
    let b = calls_list(p, gs, i + 1);
    assert(calls_list(p, gs, i) == a + b);
    super::btrecurse::lemma_calls_into(p, gs[i], 0);
    if t < a.len() {
        assert(calls_list(p, gs, i)[t] == a[t]);
        assert(gs[i] == p.insts@[a[t]]->Recurse_group);
    } else {
        assert(calls_list(p, gs, i)[t] == b[t - a.len()]);
        lemma_calls_list_in(p, gs, i + 1, t - a.len());
        let u = choose|u: int| i + 1 <= u < gs.len() && #[trigger] gs[u] == p.insts@[b[t - a.len()]]->Recurse_group;
        assert(i <= u < gs.len());
    }
}

/// A call into `gs[u]`, `u` in `i..`, is among [`calls_list`]' from `i`.
proof fn lemma_calls_list_has(p: Program<u8>, gs: Seq<u32>, i: int, u: int, j: int)
    requires
        0 <= i <= u < gs.len(),
        0 <= j < p.insts@.len(),
        p.insts@[j] matches Inst::Recurse { group, .. } && group == gs[u],
    ensures
        exists|t: int| 0 <= t < calls_list(p, gs, i).len() && #[trigger] calls_list(p, gs, i)[t] == j,
    decreases u - i,
{
    let a = super::btrecurse::calls_into(p, gs[i], 0);
    let b = calls_list(p, gs, i + 1);
    assert(calls_list(p, gs, i) == a + b);
    if u == i {
        super::btrecrun::lemma_calls_has(p, gs[i], 0, j);
        let t = choose|t: int| 0 <= t < a.len() && #[trigger] a[t] == j;
        assert(calls_list(p, gs, i)[t] == j);
    } else {
        lemma_calls_list_has(p, gs, i + 1, u, j);
        let t = choose|t: int| 0 <= t < b.len() && #[trigger] b[t] == j;
        assert(calls_list(p, gs, i)[a.len() + t] == j);
    }
}

/// What the compare over [`condr_calls`]' sites answers (BT-cond-R): at
/// the mark of a call at `j = sitek[s]` into group `g`, some listed
/// call's site is `s` exactly when `(?(Rn)`'s n is `g`, or `g` is in
/// `(?(R&name)`'s list (`spec::cond_r_holds` over `spec::rec_group_c`),
/// the sites and the calls being one to one (`btsim::bt_code`'s sites).
pub(crate) proof fn lemma_condr_answers(p: Program<u8>, l: BtLay, cond: Condition, s: int)
    requires
        cond is RecursionGroup || (cond matches Condition::RecursionList(i) && (i as int) < p.lists@.len()),
        0 <= s < nsites(l),
        0 <= l.sitek[s] < p.insts@.len(),
        l.site[l.sitek[s]] == s,
        p.insts@[l.sitek[s]] is Recurse,
        forall|k: int|
            0 <= k < p.insts@.len() ==> #[trigger] l.site[k] == -1 || (0 <= l.site[k] < nsites(l) && l.sitek[l.site[k]]
                == k),
    ensures
        ({
            let g = p.insts@[l.sitek[s]]->Recurse_group as int;
            let cs = condr_calls(p, cond);
            (exists|i: int| 0 <= i < cs.len() && #[trigger] l.site[cs[i]] == s) == match cond {
                Condition::RecursionGroup(n) => g == n as int,
                Condition::RecursionList(li) => crate::vm::spec::in_list(p.lists@[li as int]@, g),
                _ => false,
            }
        }),
{
    let j = l.sitek[s];
    let g = p.insts@[j]->Recurse_group;
    let cs = condr_calls(p, cond);
    lemma_condr_calls(p, cond);
    match cond {
        Condition::RecursionGroup(n) => {
            super::btrecurse::lemma_calls_into(p, n, 0);
            if exists|i: int| 0 <= i < cs.len() && #[trigger] l.site[cs[i]] == s {
                let i = choose|i: int| 0 <= i < cs.len() && #[trigger] l.site[cs[i]] == s;
                assert(l.sitek[l.site[cs[i]]] == cs[i]);
                assert(cs[i] == j);
            }
            if g == n {
                super::btrecrun::lemma_calls_has(p, n, 0, j);
                let t = choose|t: int| 0 <= t < cs.len() && #[trigger] cs[t] == j;
                assert(l.site[cs[t]] == s);
            }
        },
        Condition::RecursionList(li) => {
            let gs = p.lists@[li as int]@;
            if exists|i: int| 0 <= i < cs.len() && #[trigger] l.site[cs[i]] == s {
                let i = choose|i: int| 0 <= i < cs.len() && #[trigger] l.site[cs[i]] == s;
                assert(l.sitek[l.site[cs[i]]] == cs[i]);
                assert(cs[i] == j);
                lemma_calls_list_in(p, gs, 0, i);
                let u = choose|u: int| 0 <= u < gs.len() && #[trigger] gs[u] == p.insts@[cs[i]]->Recurse_group;
                assert(gs[u] as int == g as int);
            }
            if crate::vm::spec::in_list(gs, g as int) {
                let u = choose|u: int| 0 <= u < gs.len() && gs[u] as int == g as int;
                lemma_calls_list_has(p, gs, 0, u, j);
                let t = choose|t: int| 0 <= t < cs.len() && #[trigger] cs[t] == j;
                assert(l.site[cs[t]] == s);
            }
        },
        _ => {},
    }
}

/// `vm_run_cs`'s step at a recursion condition (`spec::cond_next_r`).
proof fn lemma_vm_cond_r(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        cond_r_inst(p.insts@[cfg.pc]),
    ensures
        run_t(p, l, v, mem, cfg, st, f) == match cond_next_r(p, cfg, st, p.insts@[cfg.pc]) {
            Some(t) => run_t(p, l, v, mem, moved(cfg, t, cfg.pos), st, (f - 1) as nat),
            None => None,
        },
{
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
}

/// A recursion condition's words at `q` (`btsim::condr_insns`), piece by
/// piece: the call link's load (to the "no" branch's head with no open
/// call), the compare (to the next head), its `b`.
proof fn lemma_condr_split(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is Cond,
        at_code(is, q, condr_insns(p, l, k, q)),
    ensures
        ({
            let cond = p.insts@[k]->cond;
            let cs = condr_calls(p, cond);
            let m = cs.len() as int;
            let nh = l.heads[p.insts@[k]->no as int];
            let yes = q + condr_len(m);
            &&& at_code(is, q, link_insns(q, l, nh))
            &&& at_code(is, q + 11, ctree_insns(l, cs, 0, q + 11, yes))
            &&& at_code(is, q + 11 + 2 * m, seq![b_to(q + 11 + 2 * m, if cond is Recursion { yes } else { nh })])
        }),
{
    reveal(condr_insns);
    let cond = p.insts@[k]->cond;
    let cs = condr_calls(p, cond);
    let m = cs.len() as int;
    let nh = l.heads[p.insts@[k]->no as int];
    let yes = q + condr_len(m);
    let a = link_insns(q, l, nh);
    let tr = ctree_insns(l, cs, 0, q + 11, yes);
    let mb = seq![b_to(q + 11 + 2 * m, if cond is Recursion { yes } else { nh })];
    lemma_ctree_len(l, cs, 0, q + 11, yes);
    assert(condr_insns(p, l, k, q) =~= a + tr + mb);
    lemma_at_code_split(is, q, a + tr, mb);
    lemma_at_code_split(is, q, a, tr);
}

/// A recursion condition's link load found the open call's frame `jj`
/// (x9 its site, at `q + 11`): the compare and the `b` past it run to the
/// next head where `spec::cond_r_holds` holds, to the "no" branch's head
/// where it does not, the registers kept.
#[verifier::spinoff_prover]
proof fn lemma_condr_found(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    c2: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    jj: int,
) -> (r: (nat, Bm, bool))
    requires
        bt_code(is, p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        cond_r_inst(p.insts@[cfg.pc]),
        condr_ok(p, l, p.insts@[cfg.pc]->cond),
        at_code(is, c.m.pc, condr_insns(p, l, cfg.pc, c.m.pc)),
        cfg.pc + 1 < p.insts@.len(),
        (p.insts@[cfg.pc]->no as int) < p.insts@.len(),
        l.heads[cfg.pc + 1] == c.m.pc + condr_len(condr_calls(p, p.insts@[cfg.pc]->cond).len() as int),
        c2.m.pc == c.m.pc + 11,
        c2.blk == c.blk && c2.fr == c.fr,
        regs_ok(c2.m),
        0 <= jj < st.len(),
        rec_open(p, st, 0) == jj,
        c2.m.x[9] == c.fr[jj * fw_l(l)],
    ensures
        exec_b(is, c2, mem, r.0) == Some(r.1),
        r.1.blk == c2.blk && r.1.fr == c2.fr && r.1.m.x == c2.m.x,
        regs_ok(r.1.m),
        r.1.m.pc == if r.2 {
            l.heads[cfg.pc + 1]
        } else {
            l.heads[p.insts@[cfg.pc]->no as int]
        },
        crate::vm::spec::cond_r_holds(p, st, p.insts@[cfg.pc]->cond) == Some(r.2),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let cond = p.insts@[k]->cond;
    let cs = condr_calls(p, cond);
    let m = cs.len() as int;
    let nh = l.heads[p.insts@[k]->no as int];
    let f0 = q + 11;
    let t = f0 + 2 * m;
    let yes = q + condr_len(m);
    lemma_condr_split(is, p, l, k, q);
    let mb = seq![b_to(t, if cond is Recursion { yes } else { nh })];
    assert(super::btsim::bt_code_u(is, p, l));
    assert(is.len() <= 0x3_FFFF);
    assert(0 <= l.heads[k + 1] < is.len());
    assert(0 <= nh < is.len());
    let fw = fw_l(l);
    lemma_rec_open(p, st, 0);
    let y = st[jj]->Rec_0;
    assert(st[jj] == ChoiceC::Rec(y) && calls_c(p, y));
    assert(frame_enc(c.fr, jj * fw, p, l, st[jj]));
    assert(forall|s: int| 0 <= s < nsites(l) ==> 0 <= #[trigger] l.sitek[s] < p.insts@.len());
    super::btrecrun::lemma_site_rec(c.fr, jj * fw, p, l, st[jj]);
    let s = c.fr[jj * fw];
    assert(y.pc == l.sitek[s]);
    assert(crate::vm::spec::rec_group_c(p, st) == Some(p.insts@[y.pc]->Recurse_group as int));
    if cond is Recursion {
        assert(m == 0);
        lemma_at(is, t, mb, 0);
        super::btrun::lemma_s_b(is, c2, mem, yes);
        let c3 = exec_b(is, c2, mem, 1)->0;
        return (1, c3, true);
    }
    lemma_condr_calls(p, cond);
    assert forall|i: int| 0 <= i < m implies 0 <= #[trigger] l.site[cs[i]] < 256 by {
        assert(inst_ok(p, l, cs[i]));
        reveal(inst_ok);
    }
    let (j5, c5, r5) = lemma_rctree(is, c2, mem, l, cs, 0, f0, yes);
    lemma_condr_answers(p, l, cond, s);
    if r5 < m {
        return (j5, c5, true);
    }
    lemma_at(is, t, mb, 0);
    super::btrun::lemma_s_b(is, c5, mem, nh);
    let c3 = exec_b(is, c5, mem, 1)->0;
    lemma_then(is, c2, c5, c3, mem, j5, 1);
    (j5 + 1, c3, false)
}

/// A recursion condition's body at `q` (`btsim::condr_insns`, BT-cond-R;
/// BT-link S4), given its words there and what the layout gives it: the
/// call link's load finds the innermost open call's frame
/// (`btrecrun::lemma_link_run` from `btlink::link_ok`, as
/// `spec::rec_open`), with none to the "no" branch's head; the compare
/// over the calls' sites answers `spec::cond_r_holds` ([`lemma_rctree`],
/// [`lemma_condr_answers`]): to the next head where the condition holds,
/// to the "no" branch's head where it does not, one `vm_run_cs` step at
/// the same position with the same stack; or the bail exit.
/// `btcond::lemma_body_cond` returns it for a recursion condition.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_condr_step(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        cond_r_inst(p.insts@[cfg.pc]),
        condr_ok(p, l, p.insts@[cfg.pc]->cond),
        at_code(is, c.m.pc, condr_insns(p, l, cfg.pc, c.m.pc)),
        cfg.pc + 1 < p.insts@.len(),
        l.heads[cfg.pc + 1] == c.m.pc + condr_len(condr_calls(p, p.insts@[cfg.pc]->cond).len() as int),
        (p.insts@[cfg.pc]->no as int) < p.insts@.len(),
        l.chg[p.insts@[cfg.pc]->no as int] > 0,
        l.chg[cfg.pc + 1] > 0,
        l.pre[cfg.pc] >= 1,
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        // Where it goes (BT-condR-u, for the read set): the bail exit or
        // the branch `spec::cond_next_r` picks, at the same place.
        !(w.nx is Bail) ==> cond_next_r(p, cfg, st, p.insts@[cfg.pc]) is Some && w.nx == Nx::Head(
            moved(cfg, cond_next_r(p, cfg, st, p.insts@[cfg.pc])->Some_0, cfg.pos),
            st,
            (f - 1) as nat,
        ),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    let inst = p.insts@[k];
    let cond = inst->cond;
    let no = inst->no as int;
    let nh = l.heads[no];
    lemma_condr_split(is, p, l, k, q);
    assert(super::btsim::bt_code_u(is, p, l));
    assert(is.len() <= 0x3_FFFF);
    assert(0 <= nh < is.len());
    assert(0 <= l.heads[k + 1] < is.len());
    // The link: the innermost open call's frame end, or 0.
    let jj = rec_open(p, st, 0);
    lemma_rec_open(p, st, 0);
    super::btlink::lemma_link_val(c.blk[blink(l)], c.fr, mem.frames, p, l, st);
    let (j1, e1) = super::btrecrun::lemma_link_run(is, c, mem, p, l, v, st, q, nh, jj);
    if e1.m.pc == bail_pc() {
        return Way { j: j1, e: e1, nx: Nx::Bail };
    }
    lemma_vm_cond_r(p, l, v, mem, cfg, st, f);
    let mut holds: bool = false;
    let mut e3: Bm = e1;
    let mut j3: nat = j1;
    if jj < 0 {
        // No open call: no recursion condition holds.
        assert(rec_open(p, st, 0) == -1);
    } else {
        let (j5, c5, h5) = lemma_condr_found(is, mem, p, l, v, c, e1, cfg, st, f, jj);
        lemma_then(is, c, e1, c5, mem, j1, j5);
        e3 = c5;
        j3 = j1 + j5;
        holds = h5;
    }
    let ti = if holds {
        k + 1
    } else {
        no
    };
    assert(e3.m.pc == l.heads[ti]);
    assert(crate::vm::spec::cond_r_holds(p, st, cond) == Some(holds));
    assert(cond_next_r(p, cfg, st, inst) == Some(ti));
    super::btrecrun::lemma_core_regs(c, e3, mem, p, l, v, st, st);
    let n2 = moved(cfg, ti, pos);
    lemma_moved_vars(e3.blk, l, cfg, ti, pos);
    let f1 = (f - 1) as nat;
    assert(pend(l, ti) == 0);
    assert(at_head(e3, mem, p, l, v, n2, st, f1));
    Way { j: j3, e: e3, nx: Nx::Head(n2, st, f1) }
}

// ---- JS1 and JS2 (the certificate) ----

/// The facts of a recursion condition's template (`btsim::condr_insns`)
/// over `m` calls' sites, from [`bd`] (BT-link S4): the call link's load
/// (`btreccert::link_f`), then `btreccert::gc` (the frame at x16 in the
/// region) through the compare and its `b`. Every exit is a head with
/// [`hd`] or the bail exit, forward, with no back edge.
pub(crate) open spec fn condr_f(m: int) -> Seq<Facts> {
    link_f(bd()) + same(2 * m + 1, gc())
}

/// The recursion condition's facts are as long as its words
/// ([`condr_len`]), and start with [`bd`].
pub(crate) proof fn lemma_condr_f_len(m: int)
    requires
        0 <= m,
    ensures
        condr_f(m).len() == condr_len(m),
        condr_f(m)[0] == bd(),
{
    assert(link_f(bd()).len() == 11);
    assert(same(2 * m + 1, gc()).len() == 2 * m + 1);
    assert(link_f(bd())[0] == bd());
}

/// A recursion condition's template at `q` (`btsim::condr_insns`,
/// BT-cond-R; BT-link S4) is certified from [`condr_f`]: the call link's
/// load (`btreccert::lemma_link_cert`, its first guard to the "no"
/// branch's head), the compare (`btreccert::lemma_ctree_gc`, to `e` past
/// the template) and its `b`, each exit with [`hd`] and forward.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_condr_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: BtLay,
    p: Program<u8>,
    k: int,
    q: int,
    e: int,
)
    requires
        lctx(is, fs, sh, l),
        8 <= q,
        0 <= k < p.insts@.len(),
        p.insts@[k] is Cond,
        condr_ok(p, l, p.insts@[k]->cond),
        forall|j: int| 0 <= j < p.insts@.len() && p.insts@[j] is Recurse ==> 0 <= #[trigger] l.site[j] < 0x100,
        at_code(is, q, condr_insns(p, l, k, q)),
        at_f(fs, q, condr_f(condr_calls(p, p.insts@[k]->cond).len() as int)),
        e == q + condr_len(condr_calls(p, p.insts@[k]->cond).len() as int),
        e < fs.len(),
        fs[e] == hd(),
        e <= l.heads[p.insts@[k]->no as int] < fs.len(),
        fs[l.heads[p.insts@[k]->no as int]] == hd(),
    ensures
        forall|x: int| q <= x < e ==> #[trigger] lok(is, fs, sh, x),
{
    let cond = p.insts@[k]->cond;
    let nh = l.heads[p.insts@[k]->no as int];
    let cs = condr_calls(p, cond);
    let m = cs.len() as int;
    let t = q + 11 + 2 * m;
    let to = if cond is Recursion {
        e
    } else {
        nh
    };
    let mb = seq![b_to(t, to)];
    let fl = link_f(bd());
    let ft = same(2 * m, gc());
    let fb = same(1, gc());
    lemma_condr_split(is, p, l, k, q);
    assert(condr_f(m) =~= fl + ft + fb);
    lemma_at_f_split(fs, q, fl + ft, fb);
    lemma_at_f_split(fs, q, fl, ft);
    assert(fs[t] == gc()) by {
        assert(fs[t] == fb[0]);
    }
    assert(fs[q + 11] == gc()) by {
        if m > 0 {
            assert(fs[q + 11] == ft[0]);
        }
    }
    // The call link's load, its first guard to the "no" branch's head.
    super::btreccert::lemma_link_cert(is, fs, sh, l, q, nh, true);
    // The compare, to `e`.
    lemma_condr_calls(p, cond);
    assert forall|j: int| 0 <= j < m implies 0 <= #[trigger] l.site[cs[j]] < 0x100 by {
        assert(p.insts@[cs[j]] is Recurse);
    }
    super::btreccert::lemma_ctree_gc(is, fs, sh, l, cs, 0, q + 11, e);
    // The `b` to the branch.
    lemma_at(is, t, mb, 0);
    lemma_br(t, to);
    assert(lok(is, fs, sh, t));
    assert forall|x: int| q <= x < e implies #[trigger] lok(is, fs, sh, x) by {
        if x < q + 11 {
        } else if x < t {
        } else {
            assert(x == t);
        }
    }
}

// ---- JS7 ----

/// [`ctree_insns`] compares with sites below the layout's only (JS7).
pub(crate) proof fn lemma_ctree_lowered(l: BtLay, cs: Seq<int>, i: int, at: int, yes: int)
    requires
        0 <= i <= cs.len(),
        forall|j: int| i <= j < cs.len() ==> 0 <= #[trigger] l.site[cs[j]] < nsites(l),
    ensures
        lowered(ctree_insns(l, cs, i, at, yes), cx(l)),
    decreases cs.len() - i,
{
    if i < cs.len() {
        lemma_ctree_lowered(l, cs, i + 1, at + 2, yes);
        let h = seq![Insn::CmpImm { n: 9, imm: l.site[cs[i]] as u32 }, bc(at + 1, Cond::Eq, yes)];
        assert(l.site[cs[i]] < nsites(l));
        assert(lowered(h, cx(l)));
        lemma_cat(h, ctree_insns(l, cs, i + 1, at + 2, yes), cx(l));
    }
}

/// A recursion condition's template (`btsim::condr_insns`) carries no
/// value of the pattern but sites below the layout's (JS7,
/// `templates::from_program_bt`): the call link's load (the link's word
/// and the frame's size, the layout's), the compare with the calls'
/// sites, a `b`.
pub(crate) proof fn lemma_condr_lowered(p: Program<u8>, l: BtLay, k: int, q: int)
    requires
        0 <= k < p.insts@.len(),
        p.insts@[k] is Cond,
        condr_ok(p, l, p.insts@[k]->cond),
        nsites(l) <= 1023,
        forall|j: int| 0 <= j < p.insts@.len() && p.insts@[j] is Recurse ==> 0 <= #[trigger] l.site[j] < nsites(l),
    ensures
        lowered(condr_insns(p, l, k, q), cx(l)),
{
    reveal(condr_insns);
    let c = cx(l);
    let cond = p.insts@[k]->cond;
    let nh = l.heads[p.insts@[k]->no as int];
    let cs = condr_calls(p, cond);
    let m = cs.len() as int;
    let yes = q + condr_len(m);
    let to = if cond is Recursion {
        yes
    } else {
        nh
    };
    let a = link_insns(q, l, nh);
    let tr = ctree_insns(l, cs, 0, q + 11, yes);
    let mb = seq![b_to(q + 11 + 2 * m, to)];
    assert(lowered(a, c));
    lemma_condr_calls(p, cond);
    assert forall|j: int| 0 <= j < m implies 0 <= #[trigger] l.site[cs[j]] < nsites(l) by {
        assert(p.insts@[cs[j]] is Recurse);
    }
    lemma_ctree_lowered(l, cs, 0, q + 11, yes);
    assert(lowered(mb, c));
    lemma_cat(a, tr, c);
    lemma_cat(a + tr, mb, c);
    assert(condr_insns(p, l, k, q) == a + tr + mb);
}

} // verus!
