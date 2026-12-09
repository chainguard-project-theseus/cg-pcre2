//! A find program's code (JF1), built and proved: the driver (`bti c;
//! movz w13`, the start scan, the start-of-line gate, the try, the gate's
//! skip and the end) before the anchored program's blocks, each block's
//! return the try's end at `r`, then the try's end and the three returns,
//! as `a64::encode_find` lays them out. [`plan_find`] lays the code out
//! and [`emit_find_planned`] emits it, proving the code
//! meets `fsim::native_find_code` (JS3) and carries the checker's
//! certificate (JS1, JS2) for every program, with the tries' facts in the
//! blocks' (`cert`'s frame).

use vstd::prelude::*;

use super::super::check::Facts;
#[cfg(verus_keep_ghost)]
use super::super::check::sub;
use super::super::check::{Cond, Insn};
use super::super::dispatch::{self, put};
#[cfg(verus_keep_ghost)]
use super::super::dispatch::{all_ok, dsize, lemma_prefix_trans, prefix};
use super::super::fsim::FindLay;
#[cfg(verus_keep_ghost)]
use super::super::fsim::{
    exits_insns, native_find_code, reset_insns, skip_insns, try_insns, tryend_insns,
};
use super::super::op::{Op, Ops, ops};
#[cfg(verus_keep_ghost)]
use super::super::op::{a64_placed, aflags_ok, link, nflags_ok, nwf_code, regs};
#[cfg(verus_keep_ghost)]
use super::super::sim::{at_code, sline_insns};
#[cfg(verus_keep_ghost)]
use super::super::sim::{lemma_rel19, lemma_rel26};
#[cfg(verus_keep_ghost)]
use super::super::validate::{hs, vshape};
use super::super::validate::{rel19_exec, rel26_exec, reset_insns_exec, sline_part, tryend_exec};
#[cfg(verus_keep_ghost)]
use super::super::vsim::{VShape, loop_insns, pre_insns};
use super::super::{FIND_TRIES, Find, Program, find_of};
#[cfg(verus_keep_ghost)]
use super::cert;
use super::{EMIT_MAX, emit_blocks, emit_scalar, emit_vec, layout, live, plan_run, put_all};
#[cfg(verus_keep_ghost)]
use super::{lemma_at_cat, lemma_at_ext, lemma_rel19_wf, lemma_rel26_wf, run_plan, scalar_facts};

verus! {

/// What the driver's code holds, at its labels: the scan's vector scan
/// (shape `sh`, when it has ranges) at 2 before its scalar loop at `h`,
/// the loop's head and run dispatch `run` to `next` or `step`, the line
/// gate at `step` to `skip`, the try at `tried`, the skip, and the end.
pub(super) open spec fn driver_at(
    is: Seq<Insn>,
    p: Program,
    f: Find,
    sh: VShape,
    run: dispatch::Disp,
    h: int,
    next: int,
    step: int,
    tried: int,
    skip: int,
    end: int,
    hst: int,
    hit: int,
) -> bool {
    &&& is.len() >= 2
    &&& is[0] == Insn::Bti
    &&& is[1] == Insn::MovzW13 { imm: FIND_TRIES }
    &&& sh.nr > 0 ==> at_code(is, 2, pre_insns(sh)) && at_code(is, 2 + 2 * sh.nr, loop_insns(sh, 2 + 2 * sh.nr, h))
    &&& scalar_facts(is, run, f.scan.run@.len() > 0, h, next, step, end)
    &&& f.line ==> at_code(is, step, sline_insns(step, p.newline, skip)) && at_code(is, skip, skip_insns(skip, p.newline, end))
    &&& at_code(is, tried, try_insns(tried, hst))
    &&& f.at_end ==> at_code(is, end, try_insns(end, hst))
    &&& !f.at_end ==> at_code(is, end, seq![Insn::B { imm: super::super::sim::rel26(end, hit + 3) }])
}

/// [`driver_at`] holds in any code it starts.
proof fn lemma_driver_ext(
    x: Seq<Insn>,
    y: Seq<Insn>,
    p: Program,
    f: Find,
    sh: VShape,
    run: dispatch::Disp,
    h: int,
    next: int,
    step: int,
    tried: int,
    skip: int,
    end: int,
    hst: int,
    hit: int,
)
    requires
        driver_at(x, p, f, sh, run, h, next, step, tried, skip, end, hst, hit),
        prefix(x, y),
    ensures
        driver_at(y, p, f, sh, run, h, next, step, tried, skip, end, hst, hit),
{
    dispatch::lemma_prefix_at(x, y, 0);
    dispatch::lemma_prefix_at(x, y, 1);
    if sh.nr > 0 {
        lemma_at_ext(x, y, 2, pre_insns(sh));
        lemma_at_ext(x, y, 2 + 2 * sh.nr, loop_insns(sh, 2 + 2 * sh.nr, h));
    }
    super::lemma_scalar_ext(x, y, run, f.scan.run@.len() > 0, h, next, step, end);
    if f.line {
        lemma_at_ext(x, y, step, sline_insns(step, p.newline, skip));
        lemma_at_ext(x, y, skip, skip_insns(skip, p.newline, end));
    }
    lemma_at_ext(x, y, tried, try_insns(tried, hst));
    if f.at_end {
        lemma_at_ext(x, y, end, try_insns(end, hst));
    } else {
        lemma_at_ext(x, y, end, seq![Insn::B { imm: super::super::sim::rel26(end, hit + 3) }]);
    }
}

/// The driver's own templates are [`all_ok`].
proof fn lemma_driver_ok(p: Program, q: int, t: int, nl: u8)
    requires
        nl == p.newline,
    ensures
        all_ok(try_insns(q, t), p),
        all_ok(sline_insns(q, nl, t), p),
        all_ok(skip_insns(q, nl, t), p),
        all_ok(seq![Insn::B { imm: super::super::sim::rel26(q, t) }], p),
        all_ok(exits_insns(), p),
{
    reveal(all_ok);
    lemma_rel26_wf(q + 1, t);
    lemma_rel26_wf(q, t);
    lemma_rel26_wf(q + 6, 2);
    lemma_rel19_wf(q, q + 5);
    lemma_rel19_wf(q + 4, t);
    lemma_rel19_wf(q + 1, t);
    lemma_rel19_wf(q + 5, q);
}

/// The try's end is [`all_ok`].
proof fn lemma_tryend_ok(p: Program, resets: u32, r: int)
    requires
        resets == (super::super::saves_all(p) & p.wmask_spec()) | 1,
    ensures
        all_ok(tryend_insns(resets, r), p),
{
    reveal(all_ok);
    let l = reset_insns(resets, 0).len() as int;
    let q = r + 2 + l;
    let hit = q + 7;
    lemma_rel19_wf(r + 1, hit);
    lemma_rel19_wf(q + 3, hit + 3);
    lemma_rel19_wf(q + 5, hit + 6);
    lemma_rel26_wf(q + 6, 2);
    lemma_reset_ok(p, resets, 0);
    let t = tryend_insns(resets, r);
    let a = seq![Insn::CmnX6, Insn::BCond { cond: Cond::Ne, imm: super::super::sim::rel19(r + 1, hit) }];
    let rs = reset_insns(resets, 0);
    let b = seq![
        Insn::SubW13,
        Insn::MovX2X12,
        Insn::CmpX2X1,
        Insn::BCond { cond: Cond::Hs, imm: super::super::sim::rel19(q + 3, hit + 3) },
        Insn::AddX2,
        Insn::CbW { r: 13, nz: false, imm: super::super::sim::rel19(q + 5, hit + 6) },
        Insn::B { imm: super::super::sim::rel26(q + 6, 2) },
    ];
    assert(t == a + rs + b);
    assert forall|j: int| 0 <= j < t.len() implies dispatch::iok(#[trigger] t[j], p) by {
        if j < 2 {
            assert(t[j] == a[j]);
        } else if j < 2 + l {
            assert(t[j] == rs[j - 2]);
        } else {
            assert(t[j] == b[j - 2 - l]);
        }
    }
}

/// The path resets are [`all_ok`].
proof fn lemma_reset_ok(p: Program, resets: u32, k: int)
    requires
        0 <= k,
        resets == (super::super::saves_all(p) & p.wmask_spec()) | 1,
    ensures
        forall|j: int| 0 <= j < reset_insns(resets, k).len() ==> dispatch::iok(#[trigger] reset_insns(resets, k)[j], p),
    decreases 32 - k,
{
    if k < 32 {
        lemma_reset_ok(p, resets, k + 1);
        if super::super::sim::bit(resets, k) {
            super::super::lemma_resets(p, k);
            let t = reset_insns(resets, k);
            let rest = reset_insns(resets, k + 1);
            assert(t == seq![Insn::StrPath { t: 6, k: k as u32 }] + rest);
            assert forall|j: int| 0 <= j < t.len() implies dispatch::iok(#[trigger] t[j], p) by {
                if j > 0 {
                    assert(t[j] == rest[j - 1]);
                }
            }
        } else {
            assert(reset_insns(resets, k) == reset_insns(resets, k + 1));
        }
    } else {
        assert(reset_insns(resets, k).len() == 0);
    }
}

/// A try at `q` to `head` ([`try_insns`]). Its own function, so
/// [`emit_driver_tail`]'s proof does not carry each push's clauses.
fn try_ops(q: usize, head: usize) -> (r: Ops)
    requires
        q + 1 < EMIT_MAX,
        head < EMIT_MAX,
    ensures
        r@ == try_insns(q as int, head as int),
        r.body(),
{
    let r = ops![Op::MarkTry, Op::Jump { imm: rel26_exec(q + 1, head) }];
    assert(r@ =~= try_insns(q as int, head as int));
    r
}

/// The start-of-line gate's skip at `q` ([`skip_insns`]). Its own
/// function, as [`try_ops`] is.
fn skip_ops(q: usize, nl: u8, end: usize) -> (r: Ops)
    requires
        q + 6 < EMIT_MAX,
        end < EMIT_MAX,
    ensures
        r@ == skip_insns(q as int, nl, end as int),
        r.body(),
{
    let r = ops![
        Op::CmpPosLen,
        Op::Br { cond: Cond::Hs, imm: rel19_exec(q + 1, end) },
        Op::LoadUnit { t: 10, m: 2 },
        Op::IncPos,
        Op::CmpWImm { n: 10, imm: nl as u32 },
        Op::Br { cond: Cond::Ne, imm: rel19_exec(q + 5, q) },
        Op::Jump { imm: rel26_exec(q + 6, 2) },
    ];
    assert(r@ =~= skip_insns(q as int, nl, end as int));
    r
}

/// [`emit_driver`]'s tail at `tried`, the end of `is`: the try, the
/// line gate's skip and the end's try or branch. Its own function, so
/// `emit_driver`'s proof stays within its rlimit.
#[verifier::spinoff_prover]
fn emit_driver_tail(is: &mut Ops, p: &Program, f: &Find, tried: usize, skip: usize, end: usize, hst: usize, hit: usize)
    requires
        all_ok(old(is)@, *p),
        old(is).low(),
        old(is)@.len() == tried,
        skip == tried + 2,
        end == if f.line { skip + 7 } else { skip as int },
        hst < EMIT_MAX,
        hit + 3 < EMIT_MAX,
        end + 2 < EMIT_MAX,
    ensures
        final(is)@.len() == if f.at_end { end + 2 } else { end + 1 },
        all_ok(final(is)@, *p),
        prefix(old(is)@, final(is)@),
        final(is).low(),
        at_code(final(is)@, tried as int, try_insns(tried as int, hst as int)),
        f.line ==> at_code(final(is)@, skip as int, skip_insns(skip as int, p.newline, end as int)),
        f.at_end ==> at_code(final(is)@, end as int, try_insns(end as int, hst as int)),
        !f.at_end ==> at_code(final(is)@, end as int, seq![Insn::B { imm: super::super::sim::rel26(end as int, hit + 3) }]),
{
    let ghost gp = *p;
    proof {
        lemma_driver_ok(gp, tried as int, hst as int, p.newline);
        lemma_driver_ok(gp, skip as int, end as int, p.newline);
        lemma_driver_ok(gp, end as int, hst as int, p.newline);
        lemma_driver_ok(gp, end as int, hit + 3, p.newline);
    }
    let ghost s4 = is@;
    let tr = try_ops(tried, hst);
    proof {
        lemma_at_cat(is@, tr@);
    }
    put_all(is, tr, Ghost(gp));
    let ghost s5 = is@;
    if f.line {
        let sk = skip_ops(skip, p.newline, end);
        proof {
            lemma_at_cat(is@, sk@);
        }
        put_all(is, sk, Ghost(gp));
    } else {
        proof {
            dispatch::lemma_prefix_refl(is@);
        }
    }
    let ghost s6 = is@;
    if f.at_end {
        let te = try_ops(end, hst);
        proof {
            lemma_at_cat(is@, te@);
        }
        put_all(is, te, Ghost(gp));
    } else {
        let tb = ops![Op::Jump { imm: rel26_exec(end, hit + 3) }];
        proof {
            assert(tb@ =~= seq![Insn::B { imm: super::super::sim::rel26(end as int, hit + 3) }]);
            lemma_at_cat(is@, tb@);
        }
        put_all(is, tb, Ghost(gp));
    }
    let ghost s7 = is@;
    proof {
        lemma_prefix_trans(s4, s5, s6);
        lemma_prefix_trans(s4, s6, s7);
        lemma_prefix_trans(s5, s6, s7);
        if f.line {
            lemma_at_ext(s6, s7, skip as int, skip_insns(skip as int, p.newline, end as int));
        }
        lemma_at_ext(s5, s7, tried as int, try_insns(tried as int, hst as int));
    }
}

/// [`emit_driver`]'s head, from the start of `is`: the landing pad and the
/// tries' count. Its own function, so `emit_driver`'s proof stays within
/// its rlimit.
fn emit_driver_head(is: &mut Ops, Ghost(p): Ghost<Program>)
    requires
        old(is)@.len() == 0,
        old(is).low(),
    ensures
        final(is)@.len() == 2,
        final(is)@[0] == Insn::Bti,
        final(is)@[1] == (Insn::MovzW13 { imm: FIND_TRIES }),
        all_ok(final(is)@, p),
        final(is).low(),
{
    proof {
        reveal(all_ok);
    }
    put(is, Op::Entry, Ghost(p));
    put(is, Op::SetTries { imm: FIND_TRIES }, Ghost(p));
}

/// Emits the driver, from the start of `is`: the entry, the scan, the
/// line gate, the try, the skip and the end.
#[verifier::spinoff_prover]
fn emit_driver(
    is: &mut Ops,
    p: &Program,
    f: &Find,
    lo: &Vec<u8>,
    w: &Vec<u8>,
    exit: bool,
    run: &dispatch::Disp,
    h: usize,
    next: usize,
    step: usize,
    tried: usize,
    skip: usize,
    end: usize,
    hst: usize,
    hit: usize,
    Ghost(cc): Ghost<int>,
)
    requires
        old(is)@.len() == 0,
        old(is).low(),
        lo@.len() <= 4,
        w@.len() == lo@.len(),
        lo@.len() > 0 ==> f.scan.run@.len() > 0 && super::super::vsim::shape_wf(vshape(lo@, w@, exit)),
        f.scan.run@.len() > 0 ==> super::super::dispatch::disp_wf(*run, cc, 2),
        cc <= 256,
        forall|c: int| 0 <= c < cc ==> super::super::templates::class_index(*p, c),
        h == if lo@.len() > 0 { 2 + 5 * lo@.len() + 11 } else { 2 },
        next == h + 4 + (if f.scan.run@.len() > 0 { dsize(*run) } else { 0 }),
        step == if f.scan.run@.len() > 0 { next + 2 } else { h + 4 },
        tried == if f.line { step + 5 } else { step as int },
        skip == tried + 2,
        end == if f.line { skip + 7 } else { skip as int },
        hst < EMIT_MAX,
        hit + 3 < EMIT_MAX,
        end + 2 < EMIT_MAX,
    ensures
        final(is)@.len() == if f.at_end { end + 2 } else { end + 1 },
        all_ok(final(is)@, *p),
        final(is).low(),
        driver_at(final(is)@, *p, *f, vshape(lo@, w@, exit), *run, h as int, next as int, step as int, tried as int, skip as int, end as int, hst as int, hit as int),
{
    let ghost gp = *p;
    let ghost sh = vshape(lo@, w@, exit);
    let nr = lo.len();
    let runs = f.scan.run.len() > 0;
    proof {
        lemma_driver_ok(gp, step as int, skip as int, p.newline);
    }
    emit_driver_head(is, Ghost(gp));
    let ghost s1 = is@;
    if nr > 0 {
        emit_vec(is, lo, w, exit, h, Ghost(gp));
    } else {
        proof {
            dispatch::lemma_prefix_refl(is@);
        }
    }
    let ghost s2 = is@;
    emit_scalar(is, run, runs, next, step, end, Ghost(gp), Ghost(cc as int));
    let ghost s3 = is@;
    if f.line {
        let sl = sline_part(true, step, p.newline, skip);
        proof {
            lemma_at_cat(is@, sl@);
        }
        put_all(is, sl, Ghost(gp));
    } else {
        proof {
            dispatch::lemma_prefix_refl(is@);
        }
    }
    let ghost s4 = is@;
    emit_driver_tail(is, p, f, tried, skip, end, hst, hit);
    let ghost s7 = is@;
    proof {
        lemma_prefix_trans(s1, s2, s3);
        lemma_prefix_trans(s3, s4, s7);
        lemma_prefix_trans(s1, s3, s7);
        dispatch::lemma_prefix_at(s1, s7, 0);
        dispatch::lemma_prefix_at(s1, s7, 1);
        assert(s1[0] == Insn::Bti && s1[1] == (Insn::MovzW13 { imm: FIND_TRIES }));
        if nr > 0 {
            lemma_prefix_trans(s2, s3, s7);
            lemma_at_ext(s2, s7, 2, pre_insns(sh));
            lemma_at_ext(s2, s7, 2 + 2 * sh.nr, loop_insns(sh, 2 + 2 * sh.nr, h as int));
        }
        super::lemma_scalar_ext(s3, s7, *run, runs, h as int, next as int, step as int, end as int);
        if f.line {
            lemma_at_ext(s4, s7, step as int, sline_insns(step as int, p.newline, skip as int));
        }
        assert(driver_at(s7, gp, *f, sh, *run, h as int, next as int, step as int, tried as int, skip as int, end as int, hst as int, hit as int));
    }
}

/// The blocks' code, laid out from `s0` with the try's end at `ret` as
/// their return, meets `sim::code_pre` for each block.
proof fn lemma_find_blocks(
    is: Seq<Insn>,
    p: Program,
    cc: int,
    lv: Seq<bool>,
    plans: Seq<super::Plan>,
    heads: Seq<u32>,
    starts: Seq<usize>,
    ret: int,
) -> (lay: Seq<(int, int, int)>)
    requires
        p.wf(),
        lv.len() == p.blocks@.len(),
        super::closed(p, lv),
        1 <= cc <= 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] p.classes@[u] as int) < cc,
        super::laid(p, cc, lv, plans, heads, starts, p.blocks@.len() as int),
        starts[p.blocks@.len() as int] == ret,
        ret < is.len() <= EMIT_MAX,
        is[ret] == Insn::CmnX6,
        forall|k: int| 0 <= k < p.blocks@.len() && #[trigger] lv[k] ==> super::block_facts(is, p, k, hs(heads), plans[k], starts[k] as int, ret),
    ensures
        lay == Seq::new(p.blocks@.len() as nat, |k: int| if lv[k] { super::lay_of(plans[k], starts[k] as int) } else { (0int, 0int, 0int) }),
        forall|b: int|
            0 <= b < p.blocks@.len() && 0 <= hs(heads)[b] < is.len() ==> #[trigger] super::super::sim::code_pre(is, p, hs(heads), ret, b, lay[b].0, lay[b].1, lay[b].2),
{
    let nb = p.blocks@.len() as int;
    let hh = hs(heads);
    let lay = Seq::new(nb as nat, |k: int| if lv[k] { super::lay_of(plans[k], starts[k] as int) } else { (0int, 0int, 0int) });
    assert(super::plain(is[ret]));
    assert forall|b: int| 0 <= b < p.blocks@.len() && 0 <= hh[b] < is.len() implies #[trigger] super::super::sim::code_pre(
        is,
        p,
        hh,
        ret,
        b,
        lay[b].0,
        lay[b].1,
        lay[b].2,
    ) by {
        if !lv[b] {
            assert(heads[b] == u32::MAX);
        }
        super::lemma_heads(p, cc, lv, plans, heads, starts, b, ret, is.len() as int);
        super::lemma_starts(p, cc, lv, plans, heads, starts, nb, b + 1, nb);
        super::lemma_starts(p, cc, lv, plans, heads, starts, nb, 0, b);
        super::lemma_block(is, p, b, hh, plans[b], cc, ret);
    }
    lay
}

/// The find code's scan, at 2: its vector scan when it has one, and its
/// scalar loop, as `native_find_code` asks.
proof fn lemma_find_scan(
    is: Seq<Insn>,
    p: Program,
    f: Find,
    cc: int,
    lo: Seq<u8>,
    w: Seq<u8>,
    exit: bool,
    run: dispatch::Disp,
    h: int,
    next: int,
    step: int,
    end: int,
)
    requires
        is.len() <= 0x8000,
        run_plan(p, f.scan, cc, lo, w, exit, run),
        cc <= 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] p.classes@[u] as int) < cc,
        lo.len() > 0 ==> at_code(is, 2, pre_insns(vshape(lo, w, exit))) && at_code(
            is,
            2 + 2 * lo.len() as int,
            loop_insns(vshape(lo, w, exit), 2 + 2 * lo.len() as int, h),
        ),
        scalar_facts(is, run, f.scan.run@.len() > 0, h, next, step, end),
        h == if lo.len() > 0 { 2 + 5 * lo.len() + 11 } else { 2 },
        next == h + 4 + (if f.scan.run@.len() > 0 { dsize(run) } else { 0 }),
        step == if f.scan.run@.len() > 0 { next + 2 } else { h + 4 },
        step < end < is.len(),
        end < EMIT_MAX,
    ensures
        h == 2 || super::super::vsim::vec_ok(is, p, f.scan, 2, h),
        super::super::sim::run_ok(is, p, f.scan, h, end, next, step),
{
    reveal(run_plan);
    let sh = vshape(lo, w, exit);
    if lo.len() > 0 {
        assert(super::super::vsim::vec_code(is, p, f.scan, 2, h, sh));
    }
    super::lemma_run_at(is, p, f.scan, run, h, next, step, end, cc);
}

/// The find code, laid out and emitted, meets `fsim::native_find_code`.
#[verifier::spinoff_prover]
proof fn lemma_find_code(
    is: Seq<Insn>,
    p: Program,
    f: Find,
    cc: int,
    lv: Seq<bool>,
    plans: Seq<super::Plan>,
    heads: Seq<u32>,
    starts: Seq<usize>,
    lo: Seq<u8>,
    w: Seq<u8>,
    exit: bool,
    run: dispatch::Disp,
    h: int,
    next: int,
    step: int,
    tried: int,
    skip: int,
    end: int,
    hst: int,
    hit: int,
    ret: int,
    lay: Seq<(int, int, int)>,
    fl: FindLay,
)
    requires
        p.wf(),
        super::super::find_ok(p, f),
        f.resets == (super::super::saves_all(p) & p.wmask_spec()) | 1,
        lv.len() == p.blocks@.len(),
        super::closed(p, lv),
        lv[p.start as int],
        1 <= cc <= 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] p.classes@[u] as int) < cc,
        super::laid(p, cc, lv, plans, heads, starts, p.blocks@.len() as int),
        starts[p.blocks@.len() as int] == ret,
        run_plan(p, f.scan, cc, lo, w, exit, run),
        h == if lo.len() > 0 { 2 + 5 * lo.len() + 11 } else { 2 },
        next == h + 4 + (if f.scan.run@.len() > 0 { dsize(run) } else { 0 }),
        step == if f.scan.run@.len() > 0 { next + 2 } else { h + 4 },
        tried == if f.line { step + 5 } else { step },
        skip == tried + 2,
        end == if f.line { skip + 7 } else { skip },
        end < ret,
        driver_at(is, p, f, vshape(lo, w, exit), run, h, next, step, tried, skip, end, hst, hit),
        hst == heads[p.start as int] as int,
        at_code(is, ret, tryend_insns(f.resets, ret)),
        hit == ret + tryend_insns(f.resets, ret).len(),
        at_code(is, hit, exits_insns()),
        is.len() == hit + 10 <= EMIT_MAX,
        forall|k: int| 0 <= k < p.blocks@.len() && #[trigger] lv[k] ==> super::block_facts(is, p, k, hs(heads), plans[k], starts[k] as int, ret),
        all_ok(is, p),
        forall|pc: int| 0 <= pc < is.len() ==> super::super::fsim::resets_cover(f.resets, #[trigger] is[pc]),
        lay == find_lay(lv, plans, starts),
        fl == (FindLay { r: ret, h, end, next, step, tried, skip }),
    ensures
        native_find_code(is, p, f, FIND_TRIES, hs(heads), lay, fl),
{
    let nb = p.blocks@.len() as int;
    super::lemma_starts(p, cc, lv, plans, heads, starts, nb, p.start as int + 1, nb);
    super::lemma_starts(p, cc, lv, plans, heads, starts, nb, 0, p.start as int);
    super::lemma_len_pos(p, p.start as int, cc, plans[p.start as int]);
    assert(hs(heads)[p.start as int] == hst);
    assert(is[ret + 0] == tryend_insns(f.resets, ret)[0]);
    reveal(find_lay);
    let lay2 = lemma_find_blocks(is, p, cc, lv, plans, heads, starts, ret);
    assert(lay2 =~= lay);
    super::super::lemma_resets_fit(p);
    lemma_find_scan(is, p, f, cc, lo, w, exit, run, h, next, step, end);
    reveal(all_ok);
    assert(forall|pc: int| 0 <= pc < is.len() ==> super::super::check::wf(#[trigger] is[pc]));
}

/// The blocks' layouts, as `native_find_code` asks for them.
#[verifier::opaque]
spec fn find_lay(lv: Seq<bool>, plans: Seq<super::Plan>, starts: Seq<usize>) -> Seq<(int, int, int)> {
    Seq::new(lv.len(), |k: int| if lv[k] { super::lay_of(plans[k], starts[k] as int) } else { (0int, 0int, 0int) })
}

/// Emits the try's end, at the end of `is`, and the three returns after it.
#[verifier::spinoff_prover]
fn emit_tail(is: &mut Ops, resets: u32, Ghost(p): Ghost<Program>)
    requires
        resets == (super::super::saves_all(p) & p.wmask_spec()) | 1,
        2 <= old(is)@.len(),
        old(is)@.len() + 2 + 16 + 7 + 10 <= EMIT_MAX,
        all_ok(old(is)@, p),
        old(is).low(),
    ensures
        final(is)@.len() == old(is)@.len() + tryend_insns(resets, old(is)@.len() as int).len() + 10,
        tryend_insns(resets, old(is)@.len() as int).len() == 2 + reset_insns(resets, 0).len() + 7,
        prefix(old(is)@, final(is)@),
        all_ok(final(is)@, p),
        final(is).low(),
        at_code(final(is)@, old(is)@.len() as int, tryend_insns(resets, old(is)@.len() as int)),
        at_code(final(is)@, old(is)@.len() + tryend_insns(resets, old(is)@.len() as int).len() as int, exits_insns()),
{
    let ghost s8 = is@;
    let ret = is.len();
    proof {
        super::super::fsim::lemma_reset_len(resets, 0);
        lemma_tryend_ok(p, resets, ret as int);
        lemma_driver_ok(p, 0, 0, p.newline);
    }
    let te = tryend_exec(resets, ret);
    proof {
        lemma_at_cat(is@, te@);
    }
    put_all(is, te, Ghost(p));
    let ghost s9 = is@;
    let ex = ops![
        Op::StorePath { t: 12, k: 0 },
        Op::Answer,
        Op::Ret,
        Op::StorePath { t: 6, k: 0 },
        Op::Answer,
        Op::Ret,
        Op::MarkTry,
        Op::StorePath { t: 12, k: 0 },
        Op::Answer,
        Op::Ret,
    ];
    proof {
        assert(ex@ =~= exits_insns());
        lemma_at_cat(is@, ex@);
    }
    put_all(is, ex, Ghost(p));
    proof {
        lemma_prefix_trans(s8, s9, is@);
        lemma_at_ext(s9, is@, ret as int, tryend_insns(resets, ret as int));
    }
}

// ---------------------------------------------------------------------
// The certificate (JS1, JS2): the anchored templates' facts, with the
// tries' added (`cert`'s frame): `x13` counted and above zero from the
// scan on, and `x12 <= x2` too from the try on.

/// The scan's head facts: the anchored head's, with the tries counted.
pub(crate) open spec fn kf() -> Facts {
    cert::hd(false, true)
}

/// The blocks' head facts: also the try's start at or before the position.
pub(crate) open spec fn gf() -> Facts {
    cert::hd(true, true)
}

/// The skip's facts (`skip_insns`), from [`kf`].
#[verifier::opaque]
pub(crate) open spec fn skip_f() -> Seq<Facts> {
    let k = kf();
    let m = Facts { nz: true, inc: true, b10: true, ..k };
    seq![k, Facts { fc: true, ..k }, Facts { fc: true, lt: true, ..k }, Facts { fc: true, lt: true, b10: true, ..k }, m, m, m]
}

/// The driver's facts, as [`emit_driver`] lays its code out.
#[verifier::opaque]
pub(crate) open spec fn driver_f(nr: int, runs: bool, rd: int, line: bool, at_end: bool) -> Seq<Facts> {
    let k = kf();
    seq![super::super::check::entry_facts(), super::super::check::entry_facts()] + (if nr > 0 {
        Seq::new(2 * nr as nat, |j: int| k) + cert::loop_f(nr, false, true)
    } else {
        seq![]
    }) + cert::scalar_ff(runs, rd, false, true) + (if line {
        cert::sline_f(cert::dd(false, true))
    } else {
        seq![]
    }) + seq![cert::dd(false, true), cert::dd(true, true)] + (if line {
        skip_f()
    } else {
        seq![]
    }) + (if at_end {
        seq![k, gf()]
    } else {
        seq![k]
    })
}

/// The try's end's facts (`tryend_insns`, with `l` resets), from [`gf`].
#[verifier::opaque]
pub(crate) open spec fn tryend_f(l: int) -> Seq<Facts> {
    let g = gf();
    seq![g, g] + Seq::new(l as nat, |j: int| g) + seq![
        g,
        Facts { nz13: false, paid: true, ..g },
        Facts { nz13: false, ..g },
        Facts { fc: true, nz13: false, ..g },
        Facts { fc: true, lt: true, nz13: false, ..g },
        Facts { nz: true, inc: true, nz13: false, ..g },
        Facts { nz: true, inc: true, ..g },
    ]
}

/// The returns' facts.
#[verifier::opaque]
pub(crate) open spec fn exits_f() -> Seq<Facts> {
    Seq::new(10, |j: int| cert::rr())
}

/// The entry, `bti c; movz w13, #tries`, is certified.
#[verifier::spinoff_prover]
proof fn lemma_entry_cert(is: Seq<Insn>, fs: Seq<Facts>)
    requires
        fs.len() == is.len(),
        is.len() > 2,
        is[0] == Insn::Bti,
        is[1] == (Insn::MovzW13 { imm: FIND_TRIES }),
        fs[0] == super::super::check::entry_facts(),
        fs[1] == super::super::check::entry_facts(),
        fs[2] == kf(),
    ensures
        cert::lok(is, fs, 0),
        cert::lok(is, fs, 1),
{
}

/// The scan's vector scan, at 2, is certified.
#[verifier::spinoff_prover]
proof fn lemma_vec_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: VShape, h: int)
    requires
        fs.len() == is.len() <= 0x8000,
        super::super::vsim::shape_wf(sh),
        at_code(is, 2, pre_insns(sh)),
        at_code(is, 2 + 2 * sh.nr, loop_insns(sh, 2 + 2 * sh.nr, h)),
        cert::at_f(fs, 2, Seq::new(2 * sh.nr as nat, |j: int| kf())),
        cert::at_f(fs, 2 + 2 * sh.nr, cert::loop_f(sh.nr, false, true)),
        h == 2 + 5 * sh.nr + 11,
        h < is.len(),
        fs[h] == kf(),
    ensures
        forall|pc: int| 2 <= pc < h ==> #[trigger] cert::lok(is, fs, pc),
{
    let t = pre_insns(sh);
    assert(t.len() == 2 * sh.nr);
    cert::lemma_pre_keeps(sh, kf());
    assert(fs[2 + 2 * sh.nr + 0] == cert::loop_f(sh.nr, false, true)[0]);
    cert::lemma_uniform(is, fs, 2, t, kf());
    cert::lemma_loop_cert(is, fs, sh, 2 + 2 * sh.nr, h, false, true);
}

/// The try, `mov x12, x2; b head`, from the step's facts, is certified.
#[verifier::spinoff_prover]
proof fn lemma_try_cert(is: Seq<Insn>, fs: Seq<Facts>, q: int, hst: int, f: Facts, g: Facts)
    requires
        fs.len() == is.len() <= 0x8000,
        at_code(is, q, try_insns(q, hst)),
        fs[q] == f,
        fs[q + 1] == g,
        f.le,
        g == (Facts { g12: true, ..f }),
        0 <= q,
        q + 1 < hst < is.len(),
        sub(fs[hst], g),
    ensures
        cert::lok(is, fs, q),
        cert::lok(is, fs, q + 1),
{
    assert(is[q + 0] == try_insns(q, hst)[0]);
    assert(is[q + 1] == try_insns(q, hst)[1]);
    cert::lemma_b_to(is, fs, q + 1, hst, g);
}

/// The gate's skip is certified.
#[verifier::spinoff_prover]
proof fn lemma_skip_cert(is: Seq<Insn>, fs: Seq<Facts>, q: int, nl: u8, end: int)
    requires
        fs.len() == is.len() <= 0x8000,
        at_code(is, q, skip_insns(q, nl, end)),
        cert::at_f(fs, q, skip_f()),
        2 < q,
        q + 7 <= end < is.len(),
        fs[end] == kf(),
        fs[2] == kf(),
    ensures
        forall|pc: int| q <= pc < q + 7 ==> #[trigger] cert::lok(is, fs, pc),
{
    reveal(skip_f);
    let t = skip_insns(q, nl, end);
    let ft = skip_f();
    lemma_rel19(q + 1, end);
    lemma_rel19(q + 5, q);
    lemma_rel26(q + 6, 2);
    assert forall|j: int| 0 <= j < 7 implies is[q + j] == t[j] && fs[q + j] == ft[j] by {}
    assert(cert::lok(is, fs, q));
    assert(cert::lok(is, fs, q + 1));
    assert(cert::lok(is, fs, q + 2));
    assert(cert::lok(is, fs, q + 3));
    assert(cert::lok(is, fs, q + 4));
    assert(super::super::check::target(q + 5, is[q + 5]) == q);
    assert(cert::lok(is, fs, q + 5));
    assert(super::super::check::target(q + 6, is[q + 6]) == 2);
    assert(cert::lok(is, fs, q + 6));
}

/// The try's end is certified.
#[verifier::spinoff_prover]
proof fn lemma_tryend_cert(is: Seq<Insn>, fs: Seq<Facts>, r: int, resets: u32)
    requires
        fs.len() == is.len() <= 0x8000,
        at_code(is, r, tryend_insns(resets, r)),
        cert::at_f(fs, r, tryend_f(reset_insns(resets, 0).len() as int)),
        cert::at_f(fs, r + tryend_insns(resets, r).len(), exits_f()),
        r + tryend_insns(resets, r).len() + 10 <= is.len(),
        2 < r,
        fs[2] == kf(),
    ensures
        forall|pc: int| r <= pc < r + tryend_insns(resets, r).len() ==> #[trigger] cert::lok(is, fs, pc),
{
    reveal(tryend_f);
    reveal(exits_f);
    let l = reset_insns(resets, 0).len() as int;
    let q = r + 2 + l;
    let hit = q + 7;
    let g = gf();
    let t = tryend_insns(resets, r);
    let ft = tryend_f(l);
    let rs = reset_insns(resets, 0);
    let a = seq![Insn::CmnX6, Insn::BCond { cond: Cond::Ne, imm: super::super::sim::rel19(r + 1, hit) }];
    let b = seq![
        Insn::SubW13,
        Insn::MovX2X12,
        Insn::CmpX2X1,
        Insn::BCond { cond: Cond::Hs, imm: super::super::sim::rel19(q + 3, hit + 3) },
        Insn::AddX2,
        Insn::CbW { r: 13, nz: false, imm: super::super::sim::rel19(q + 5, hit + 6) },
        Insn::B { imm: super::super::sim::rel26(q + 6, 2) },
    ];
    assert(t == a + rs + b);
    assert(t.len() == l + 9);
    let fa = seq![g, g];
    let fr = Seq::new(l as nat, |j: int| g);
    let fb = seq![
        g,
        Facts { nz13: false, paid: true, ..g },
        Facts { nz13: false, ..g },
        Facts { fc: true, nz13: false, ..g },
        Facts { fc: true, lt: true, nz13: false, ..g },
        Facts { nz: true, inc: true, nz13: false, ..g },
        Facts { nz: true, inc: true, ..g },
    ];
    assert(ft == fa + fr + fb);
    super::super::sim::lemma_at_code_split(is, r, a + rs, b);
    super::super::sim::lemma_at_code_split(is, r, a, rs);
    cert::lemma_at_f_split(fs, r, fa + fr, fb);
    cert::lemma_at_f_split(fs, r, fa, fr);
    assert(fs[hit + 0] == exits_f()[0]);
    assert(fs[hit + 3] == exits_f()[3]);
    assert(fs[hit + 6] == exits_f()[6]);
    lemma_rel19(r + 1, hit);
    lemma_rel19(q + 3, hit + 3);
    lemma_rel19(q + 5, hit + 6);
    lemma_rel26(q + 6, 2);
    assert(is[r + 0] == a[0] && fs[r + 0] == fa[0]);
    assert(is[r + 1] == a[1] && fs[r + 1] == fa[1]);
    assert(fs[q + 0] == fb[0]);
    if l > 0 {
        assert(fs[r + 2 + 0] == fr[0]);
    }
    assert(cert::lok(is, fs, r));
    assert(cert::lok(is, fs, r + 1));
    if l > 0 {
        cert::lemma_reset_keeps(resets, 0, g);
        cert::lemma_uniform(is, fs, r + 2, rs, g);
    }
    assert forall|j: int| 0 <= j < 7 implies is[q + j] == b[j] && fs[q + j] == fb[j] by {}
    assert(cert::lok(is, fs, q));
    assert(cert::lok(is, fs, q + 1));
    assert(cert::lok(is, fs, q + 2));
    assert(cert::lok(is, fs, q + 3));
    assert(cert::lok(is, fs, q + 4));
    assert(cert::lok(is, fs, q + 5));
    assert(super::super::check::target(q + 6, is[q + 6]) == 2);
    assert(cert::lok(is, fs, q + 6));
}

/// The returns are certified.
#[verifier::spinoff_prover]
proof fn lemma_exits_cert(is: Seq<Insn>, fs: Seq<Facts>, hit: int)
    requires
        fs.len() == is.len(),
        at_code(is, hit, exits_insns()),
        cert::at_f(fs, hit, exits_f()),
        0 <= hit,
        hit + 10 == is.len(),
    ensures
        forall|pc: int| hit <= pc < hit + 10 ==> #[trigger] cert::lok(is, fs, pc),
{
    reveal(exits_f);
    assert forall|j: int| 0 <= j < 10 implies is[hit + j] == exits_insns()[j] && fs[hit + j] == cert::rr() by {}
    assert forall|pc: int| hit <= pc < hit + 10 implies #[trigger] cert::lok(is, fs, pc) by {
        let j = pc - hit;
        assert(is[hit + j] == exits_insns()[j]);
        if j + 1 < 10 {
            assert(fs[hit + (j + 1)] == cert::rr());
        }
    }
}

/// `a`'s facts held from `q` are held in `a` with more after it.
proof fn lemma_at_f_more(a: Seq<Facts>, b: Seq<Facts>, q: int, x: Seq<Facts>)
    requires
        cert::at_f(a, q, x),
    ensures
        cert::at_f(a + b, q, x),
{
    assert forall|j: int| 0 <= j < x.len() implies #[trigger] (a + b)[q + j] == x[j] by {
        assert((a + b)[q + j] == a[q + j]);
    }
}

/// The second part of a concatenation is held after the first.
proof fn lemma_at_f_after(a: Seq<Facts>, b: Seq<Facts>)
    ensures
        cert::at_f(a + b, a.len() as int, b),
{
    assert forall|j: int| 0 <= j < b.len() implies #[trigger] (a + b)[a.len() + j] == b[j] by {}
}

/// The scan's facts' lengths.
proof fn lemma_scan_f_len(nr: int, runs: bool, rd: int)
    requires
        0 <= nr <= 4,
        0 <= rd,
    ensures
        nr > 0 ==> cert::loop_f(nr, false, true).len() == 3 * nr + 11,
        cert::scalar_ff(runs, rd, false, true).len() == 4 + (if runs { rd + 2 } else { 0 }),
{
    reveal(cert::scalar_ff);
    if nr > 0 {
        super::super::vsim::lemma_mask_len(VShape { nr, exit: false, lo: seq![], w: seq![] }, nr);
    }
}

/// The driver's facts, split into its parts, and the facts at its labels.
#[verifier::spinoff_prover]
proof fn lemma_driver_split(fs: Seq<Facts>, nr: int, runs: bool, rd: int, line: bool, at_end: bool, h: int, step: int, tried: int, skip: int, end: int)
    requires
        0 <= nr <= 4,
        0 <= rd,
        nr > 0 ==> runs,
        h == if nr > 0 { 2 + 5 * nr + 11 } else { 2 },
        step == h + 4 + (if runs { rd + 2 } else { 0 }),
        tried == if line { step + 5 } else { step },
        skip == tried + 2,
        end == if line { skip + 7 } else { skip },
        cert::at_f(fs, 0, driver_f(nr, runs, rd, line, at_end)),
    ensures
        fs[0] == super::super::check::entry_facts(),
        fs[1] == super::super::check::entry_facts(),
        fs[2] == kf(),
        fs[h] == kf(),
        fs[step] == cert::dd(false, true),
        fs[tried] == cert::dd(false, true),
        fs[tried + 1] == cert::dd(true, true),
        fs[end] == kf(),
        at_end ==> fs[end + 1] == gf(),
        nr > 0 ==> cert::at_f(fs, 2, Seq::new(2 * nr as nat, |j: int| kf())) && cert::at_f(fs, 2 + 2 * nr, cert::loop_f(nr, false, true)),
        cert::at_f(fs, h, cert::scalar_ff(runs, rd, false, true)),
        line ==> cert::at_f(fs, step, cert::sline_f(cert::dd(false, true))) && cert::at_f(fs, skip, skip_f()) && fs[skip] == kf(),
{
    reveal(driver_f);
    reveal(skip_f);
    let k = kf();
    let e2 = seq![super::super::check::entry_facts(), super::super::check::entry_facts()];
    let fv = if nr > 0 { Seq::new(2 * nr as nat, |j: int| k) + cert::loop_f(nr, false, true) } else { seq![] };
    let fsc = cert::scalar_ff(runs, rd, false, true);
    let fl = if line { cert::sline_f(cert::dd(false, true)) } else { seq![] };
    let ft = seq![cert::dd(false, true), cert::dd(true, true)];
    let fk = if line { skip_f() } else { seq![] };
    let fe = if at_end { seq![k, gf()] } else { seq![k] };
    lemma_scan_f_len(nr, runs, rd);
    assert(driver_f(nr, runs, rd, line, at_end) == e2 + fv + fsc + fl + ft + fk + fe);
    cert::lemma_at_f_split(fs, 0, e2 + fv + fsc + fl + ft + fk, fe);
    cert::lemma_at_f_split(fs, 0, e2 + fv + fsc + fl + ft, fk);
    cert::lemma_at_f_split(fs, 0, e2 + fv + fsc + fl, ft);
    cert::lemma_at_f_split(fs, 0, e2 + fv + fsc, fl);
    cert::lemma_at_f_split(fs, 0, e2 + fv, fsc);
    cert::lemma_at_f_split(fs, 0, e2, fv);
    assert(fv.len() == h - 2);
    assert(fsc.len() == step - h);
    assert(fl.len() == tried - step);
    assert(fk.len() == end - skip);
    assert(fs[0int + 0] == e2[0] && fs[0int + 1] == e2[1]);
    assert(fs[h + 0] == fsc[0]);
    assert(fsc[0] == k) by {
        reveal(cert::scalar_ff);
        assert(cert::head_f(false, true)[0] == k);
    }
    assert(fs[tried + 0] == ft[0] && fs[tried + 1] == ft[1]);
    assert(fs[end + 0] == fe[0]);
    if at_end {
        assert(fs[end + 1] == fe[1]);
    }
    if nr > 0 {
        assert(fs[2int + 0] == fv[0]);
        cert::lemma_at_f_split(fs, 2, Seq::new(2 * nr as nat, |j: int| k), cert::loop_f(nr, false, true));
    } else {
        assert(fs[2int] == fs[h]);
    }
    if line {
        assert(fs[step + 0] == fl[0]);
        assert(fs[skip + 0] == fk[0]);
    } else {
        assert(fs[step] == fs[tried]);
    }
}

/// The driver is certified, given the facts at the blocks' start head and
/// at the miss's return.
#[verifier::spinoff_prover]
proof fn lemma_driver_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    p: Program,
    f: Find,
    lo: Seq<u8>,
    w: Seq<u8>,
    exit: bool,
    run: dispatch::Disp,
    cc: int,
    h: int,
    next: int,
    step: int,
    tried: int,
    skip: int,
    end: int,
    hst: int,
    hit: int,
)
    requires
        fs.len() == is.len() <= 0x8000,
        lo.len() <= 4,
        w.len() == lo.len(),
        lo.len() > 0 ==> f.scan.run@.len() > 0 && super::super::vsim::shape_wf(vshape(lo, w, exit)),
        f.scan.run@.len() > 0 ==> dispatch::disp_wf(run, cc, 2),
        cc <= 256,
        h == if lo.len() > 0 { 2 + 5 * lo.len() + 11 } else { 2 },
        next == h + 4 + (if f.scan.run@.len() > 0 { dsize(run) } else { 0 }),
        step == if f.scan.run@.len() > 0 { next + 2 } else { h + 4 },
        tried == if f.line { step + 5 } else { step },
        skip == tried + 2,
        end == if f.line { skip + 7 } else { skip },
        driver_at(is, p, f, vshape(lo, w, exit), run, h, next, step, tried, skip, end, hst, hit),
        cert::at_f(fs, 0, driver_f(lo.len() as int, f.scan.run@.len() > 0, if f.scan.run@.len() > 0 { dsize(run) } else { 0 }, f.line, f.at_end)),
        (if f.at_end { end + 2 } else { end + 1 }) <= hst < is.len(),
        sub(fs[hst], gf()),
        end < hit + 3 < is.len(),
        sub(fs[hit + 3], kf()),
    ensures
        forall|pc: int| 0 <= pc < (if f.at_end { end + 2 } else { end + 1 }) ==> #[trigger] cert::lok(is, fs, pc),
        fs[2] == kf(),
{
    let nr = lo.len() as int;
    let runs = f.scan.run@.len() > 0;
    let rd = if runs { dsize(run) } else { 0 };
    assert(rd >= 0) by {
        reveal_with_fuel(dispatch::tsize, 1);
    }
    let sh = vshape(lo, w, exit);
    let k = kf();
    lemma_driver_split(fs, nr, runs, rd, f.line, f.at_end, h, step, tried, skip, end);
    lemma_entry_cert(is, fs);
    if nr > 0 {
        lemma_vec_cert(is, fs, sh, h);
    }
    cert::lemma_scalar_o(is, run, runs, h, next, step, end);
    cert::lemma_scalar_cert(is, fs, run, runs, h, next, step, end, cc, false, true);
    if f.line {
        cert::lemma_sline(is, fs, step, p.newline, skip, cert::dd(false, true), false, true);
        lemma_skip_cert(is, fs, skip, p.newline, end);
    }
    lemma_try_cert(is, fs, tried, hst, cert::dd(false, true), cert::dd(true, true));
    if f.at_end {
        lemma_try_cert(is, fs, end, hst, k, gf());
    } else {
        assert(is[end + 0] == seq![Insn::B { imm: super::super::sim::rel26(end, hit + 3) }][0]);
        cert::lemma_b_to(is, fs, end, hit + 3, k);
    }
}

/// The find code's facts: the driver's, each live block's with the tries'
/// facts, the try's end's and the returns'.
#[verifier::opaque]
pub(super) open spec fn find_f(
    p: Program,
    lv: Seq<bool>,
    plans: Seq<super::Plan>,
    nr: int,
    runs: bool,
    rd: int,
    line: bool,
    at_end: bool,
    l: int,
) -> Seq<Facts> {
    cert::prog_f(driver_f(nr, runs, rd, line, at_end), p, lv, plans, p.blocks@.len() as int, true, true) + tryend_f(l) + exits_f()
}

/// The driver's facts are as long as its code.
proof fn lemma_driver_len(nr: int, runs: bool, rd: int, line: bool, at_end: bool)
    requires
        0 <= nr <= 4,
        0 <= rd,
    ensures
        driver_f(nr, runs, rd, line, at_end).len() == 2 + (if nr > 0 { 5 * nr + 11 } else { 0 }) + 4 + (if runs { rd + 2 } else { 0 }) + (if line { 5int } else { 0 }) + 2 + (if line { 7int } else { 0 }) + (if at_end { 2int } else { 1 }),
{
    reveal(driver_f);
    reveal(skip_f);
    lemma_scan_f_len(nr, runs, rd);
}

/// Where [`find_f`] holds each part's facts.
#[verifier::spinoff_prover]
proof fn lemma_find_f_at(
    p: Program,
    cc: int,
    lv: Seq<bool>,
    plans: Seq<super::Plan>,
    heads: Seq<u32>,
    starts: Seq<usize>,
    nr: int,
    runs: bool,
    rd: int,
    line: bool,
    at_end: bool,
    l: int,
    ret: int,
    hit: int,
)
    requires
        p.wf(),
        p.slots <= 32,
        lv.len() == p.blocks@.len(),
        lv[p.start as int],
        super::laid(p, cc, lv, plans, heads, starts, p.blocks@.len() as int),
        starts[p.blocks@.len() as int] <= EMIT_MAX,
        0 <= nr <= 4,
        0 <= rd,
        0 <= l,
        starts[0] == driver_f(nr, runs, rd, line, at_end).len(),
        starts[p.blocks@.len() as int] == ret,
        hit == ret + 2 + l + 7,
    ensures
        ({
            let fs = find_f(p, lv, plans, nr, runs, rd, line, at_end, l);
            &&& fs.len() == hit + 10
            &&& cert::at_f(fs, 0, driver_f(nr, runs, rd, line, at_end))
            &&& forall|k: int|
                0 <= k < p.blocks@.len() && #[trigger] lv[k] ==> cert::at_f(fs, starts[k] as int, cert::block_f(p.blocks@[k], p.slots as int, p.newline, p.width_spec() as int, plans[k], true, true))
            &&& cert::at_f(fs, ret, tryend_f(l))
            &&& cert::at_f(fs, hit, exits_f())
            &&& fs[heads[p.start as int] as int] == gf()
            &&& fs[hit + 3] == cert::rr()
            &&& fs[ret] == gf()
            &&& fs[0] == super::super::check::entry_facts()
        }),
{
    reveal(find_f);
    reveal(driver_f);
    reveal(tryend_f);
    reveal(exits_f);
    let nb = p.blocks@.len() as int;
    let d = driver_f(nr, runs, rd, line, at_end);
    let b = cert::prog_f(d, p, lv, plans, nb, true, true);
    let t = tryend_f(l);
    let e = exits_f();
    let fs = b + t + e;
    cert::lemma_prog_f(d, p, cc, lv, plans, heads, starts, nb, true, true);
    lemma_at_f_more(b, t, 0, d);
    lemma_at_f_more(b + t, e, 0, d);
    lemma_at_f_after(b, t);
    lemma_at_f_more(b + t, e, ret, t);
    lemma_at_f_after(b + t, e);
    assert forall|k: int| 0 <= k < nb && #[trigger] lv[k] implies cert::at_f(fs, starts[k] as int, cert::block_f(p.blocks@[k], p.slots as int, p.newline, p.width_spec() as int, plans[k], true, true)) by {
        lemma_at_f_more(b, t, starts[k] as int, cert::block_f(p.blocks@[k], p.slots as int, p.newline, p.width_spec() as int, plans[k], true, true));
        lemma_at_f_more(b + t, e, starts[k] as int, cert::block_f(p.blocks@[k], p.slots as int, p.newline, p.width_spec() as int, plans[k], true, true));
    }
    let s = p.start as int;
    super::lemma_starts(p, cc, lv, plans, heads, starts, nb, s + 1, nb);
    super::lemma_len_pos(p, s, cc, plans[s]);
    cert::lemma_block_f(p, s, cc, plans[s], true, true);
    assert(fs[starts[s] + 0] == cert::block_f(p.blocks@[s], p.slots as int, p.newline, p.width_spec() as int, plans[s], true, true)[0]);
    assert(fs[hit + 3] == e[3]);
    assert(fs[0int + 0] == d[0]);
    assert(fs[ret + 0] == t[0]);
}

/// The find code is certified by [`find_f`] (JS1, JS2).
#[verifier::spinoff_prover]
proof fn lemma_find_cert(
    is: Seq<Insn>,
    p: Program,
    f: Find,
    cc: int,
    lv: Seq<bool>,
    plans: Seq<super::Plan>,
    heads: Seq<u32>,
    starts: Seq<usize>,
    lo: Seq<u8>,
    w: Seq<u8>,
    exit: bool,
    run: dispatch::Disp,
    h: int,
    next: int,
    step: int,
    tried: int,
    skip: int,
    end: int,
    hst: int,
    hit: int,
    ret: int,
)
    requires
        p.wf(),
        p.slots <= 32,
        lv.len() == p.blocks@.len(),
        super::closed(p, lv),
        lv[p.start as int],
        1 <= cc <= 256,
        super::laid(p, cc, lv, plans, heads, starts, p.blocks@.len() as int),
        starts[0] == if f.at_end { end + 2 } else { end + 1 },
        starts[p.blocks@.len() as int] == ret,
        run_plan(p, f.scan, cc, lo, w, exit, run),
        h == if lo.len() > 0 { 2 + 5 * lo.len() + 11 } else { 2 },
        next == h + 4 + (if f.scan.run@.len() > 0 { dsize(run) } else { 0 }),
        step == if f.scan.run@.len() > 0 { next + 2 } else { h + 4 },
        tried == if f.line { step + 5 } else { step },
        skip == tried + 2,
        end == if f.line { skip + 7 } else { skip },
        driver_at(is, p, f, vshape(lo, w, exit), run, h, next, step, tried, skip, end, hst, hit),
        hst == heads[p.start as int] as int,
        at_code(is, ret, tryend_insns(f.resets, ret)),
        hit == ret + tryend_insns(f.resets, ret).len(),
        tryend_insns(f.resets, ret).len() == 2 + reset_insns(f.resets, 0).len() + 7,
        at_code(is, hit, exits_insns()),
        is.len() == hit + 10 <= EMIT_MAX,
        forall|k: int| 0 <= k < p.blocks@.len() && #[trigger] lv[k] ==> super::block_facts(is, p, k, hs(heads), plans[k], starts[k] as int, ret),
    ensures
        cert::lcert(
            is,
            find_f(
                p,
                lv,
                plans,
                lo.len() as int,
                f.scan.run@.len() > 0,
                if f.scan.run@.len() > 0 { dsize(run) } else { 0 },
                f.line,
                f.at_end,
                reset_insns(f.resets, 0).len() as int,
            ),
        ),
{
    reveal(run_plan);
    let nb = p.blocks@.len() as int;
    let nr = lo.len() as int;
    let runs = f.scan.run@.len() > 0;
    let rd = if runs { dsize(run) } else { 0 };
    assert(rd >= 0) by {
        reveal_with_fuel(dispatch::tsize, 1);
    }
    let l = reset_insns(f.resets, 0).len() as int;
    let fs = find_f(p, lv, plans, nr, runs, rd, f.line, f.at_end, l);
    lemma_driver_len(nr, runs, rd, f.line, f.at_end);
    lemma_find_f_at(p, cc, lv, plans, heads, starts, nr, runs, rd, f.line, f.at_end, l, ret, hit);
    assert forall|k: int| 0 <= k < nb && #[trigger] lv[k] implies cert::block_o(is, p, k, hs(heads), plans[k], starts[k] as int, ret) by {
        cert::lemma_block_o(is, p, k, hs(heads), plans[k], starts[k] as int, ret);
    }
    super::lemma_starts(p, cc, lv, plans, heads, starts, nb, 0, nb);
    assert((if f.at_end { end + 2 } else { end + 1 }) <= hst < is.len() && end < hit + 3) by {
        let s = p.start as int;
        super::lemma_starts(p, cc, lv, plans, heads, starts, nb, 0, s);
        super::lemma_starts(p, cc, lv, plans, heads, starts, nb, s + 1, nb);
        super::lemma_len_pos(p, s, cc, plans[s]);
    }
    lemma_driver_cert(is, fs, p, f, lo, w, exit, run, cc, h, next, step, tried, skip, end, hst, hit);
    // The blocks.
    assert(cert::rok(is, fs, ret, starts[nb] as int, true, true)) by {
        reveal(cert::rok);
    }
    cert::lemma_blocks_cert(is, fs, p, cc, lv, plans, heads, starts, nb, ret, true, true);
    // The try's end and the returns.
    lemma_tryend_cert(is, fs, ret, f.resets);
    lemma_exits_cert(is, fs, hit);
    assert forall|pc: int| 0 <= pc < is.len() implies #[trigger] cert::lok(is, fs, pc) by {
        if pc < starts[0] {
        } else if pc < ret {
        } else if pc < hit {
        } else {
        }
    }
}

/// Code that is [`all_ok`] stores only to the path slots the try's end
/// sets back (`fsim::resets_cover`).
proof fn lemma_cover(is: Seq<Insn>, p: Program, resets: u32)
    requires
        all_ok(is, p),
        resets == (super::super::saves_all(p) & p.wmask_spec()) | 1,
    ensures
        forall|pc: int| 0 <= pc < is.len() ==> super::super::fsim::resets_cover(resets, #[trigger] is[pc]),
{
    reveal(all_ok);
    assert forall|pc: int| 0 <= pc < is.len() implies super::super::fsim::resets_cover(resets, #[trigger] is[pc]) by {
        assert(dispatch::iok(is[pc], p));
        match is[pc] {
            Insn::StrX2 { b, k } => {
                if b == 4 {
                    super::super::lemma_resets(p, k as int);
                }
            },
            Insn::StrPath { k, .. } => {
                super::super::lemma_resets(p, k as int);
            },
            _ => {},
        }
    }
}

/// The find code, once emitted, meets `fsim::native_find_code` and is
/// certified by [`find_f`].
#[verifier::spinoff_prover]
proof fn lemma_find_done(
    s7: Seq<Insn>,
    s8: Seq<Insn>,
    is: Seq<Insn>,
    p: Program,
    f: Find,
    cc: int,
    lv: Seq<bool>,
    plans: Seq<super::Plan>,
    heads: Seq<u32>,
    starts: Seq<usize>,
    lo: Seq<u8>,
    w: Seq<u8>,
    exit: bool,
    run: dispatch::Disp,
    h: int,
    next: int,
    step: int,
    tried: int,
    skip: int,
    end: int,
    hst: int,
    hit: int,
    ret: int,
)
    requires
        p.wf(),
        p.slots <= 32,
        super::super::find_ok(p, f),
        f.resets == (super::super::saves_all(p) & p.wmask_spec()) | 1,
        lv.len() == p.blocks@.len(),
        super::closed(p, lv),
        lv[p.start as int],
        1 <= cc <= 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] p.classes@[u] as int) < cc,
        super::laid(p, cc, lv, plans, heads, starts, p.blocks@.len() as int),
        starts[0] == if f.at_end { end + 2 } else { end + 1 },
        starts[p.blocks@.len() as int] == ret,
        run_plan(p, f.scan, cc, lo, w, exit, run),
        h == if lo.len() > 0 { 2 + 5 * lo.len() + 11 } else { 2 },
        next == h + 4 + (if f.scan.run@.len() > 0 { dsize(run) } else { 0 }),
        step == if f.scan.run@.len() > 0 { next + 2 } else { h + 4 },
        tried == if f.line { step + 5 } else { step },
        skip == tried + 2,
        end == if f.line { skip + 7 } else { skip },
        driver_at(s7, p, f, vshape(lo, w, exit), run, h, next, step, tried, skip, end, hst, hit),
        prefix(s7, s8),
        prefix(s8, is),
        forall|k: int| 0 <= k < p.blocks@.len() && #[trigger] lv[k] ==> super::block_facts(s8, p, k, hs(heads), plans[k], starts[k] as int, ret),
        hst == heads[p.start as int] as int,
        at_code(is, ret, tryend_insns(f.resets, ret)),
        hit == ret + tryend_insns(f.resets, ret).len(),
        tryend_insns(f.resets, ret).len() == 2 + reset_insns(f.resets, 0).len() + 7,
        at_code(is, hit, exits_insns()),
        is.len() == hit + 10 <= EMIT_MAX,
        all_ok(is, p),
        forall|pc: int| 0 <= pc < is.len() ==> super::super::fsim::resets_cover(f.resets, #[trigger] is[pc]),
    ensures
        native_find_code(is, p, f, FIND_TRIES, hs(heads), find_lay(lv, plans, starts), FindLay { r: ret, h, end, next, step, tried, skip }),
        cert::lcert(
            is,
            find_f(
                p,
                lv,
                plans,
                lo.len() as int,
                f.scan.run@.len() > 0,
                if f.scan.run@.len() > 0 { dsize(run) } else { 0 },
                f.line,
                f.at_end,
                reset_insns(f.resets, 0).len() as int,
            ),
        ),
        aflags_ok(is),
{
    let nb = p.blocks@.len() as int;
    lemma_prefix_trans(s7, s8, is);
    lemma_driver_ext(s7, is, p, f, vshape(lo, w, exit), run, h, next, step, tried, skip, end, hst, hit);
    assert forall|k: int| 0 <= k < nb && #[trigger] lv[k] implies super::block_facts(is, p, k, hs(heads), plans[k], starts[k] as int, ret) by {
        super::lemma_block_facts_ext(s8, is, p, k, hs(heads), plans[k], starts[k] as int, ret);
    }
    super::lemma_starts(p, cc, lv, plans, heads, starts, nb, 0, nb);
    lemma_find_code(is, p, f, cc, lv, plans, heads, starts, lo, w, exit, run, h, next, step, tried, skip, end, hst, hit, ret, find_lay(lv, plans, starts), FindLay { r: ret, h, end, next, step, tried, skip });
    lemma_find_cert(is, p, f, cc, lv, plans, heads, starts, lo, w, exit, run, h, next, step, tried, skip, end, hst, hit, ret);
    super::flags::lemma_find_flags(is, p, f, cc, lv, plans, heads, starts, lo, w, exit, run, h, next, step, tried, skip, end, hst, hit, ret);
}

/// Emits the find code laid out as given: the driver, the blocks, the
/// try's end and the returns; it meets `fsim::native_find_code` and is
/// certified by [`find_f`].
#[verifier::spinoff_prover]
fn emit_find_code(
    p: &Program,
    f: &Find,
    cc: usize,
    lv: &Vec<bool>,
    plans: &Vec<super::Plan>,
    heads: &Vec<u32>,
    starts: &Vec<usize>,
    lo: &Vec<u8>,
    w: &Vec<u8>,
    exit: bool,
    run: &dispatch::Disp,
    h: usize,
    next: usize,
    step: usize,
    tried: usize,
    skip: usize,
    end: usize,
    hst: usize,
    hit: usize,
    ret: usize,
) -> (is: Ops)
    requires
        p.wf(),
        super::super::find_ok(*p, *f),
        f.resets == (super::super::saves_all(*p) & p.wmask_spec()) | 1,
        lv@.len() == p.blocks@.len(),
        super::closed(*p, lv@),
        lv@[p.start as int],
        1 <= cc <= 256,
        forall|c: int| 0 <= c < cc ==> super::super::templates::class_index(*p, c),
        forall|u: int| 0 <= u < 256 ==> (#[trigger] p.classes@[u] as int) < cc,
        super::laid(*p, cc as int, lv@, plans@, heads@, starts@, p.blocks@.len() as int),
        starts@[0] == if f.at_end { end + 2 } else { end + 1 },
        starts@[p.blocks@.len() as int] == ret,
        run_plan(*p, f.scan, cc as int, lo@, w@, exit, *run),
        h == if lo@.len() > 0 { 2 + 5 * lo@.len() + 11 } else { 2 },
        next == h + 4 + (if f.scan.run@.len() > 0 { dsize(*run) } else { 0 }),
        step == if f.scan.run@.len() > 0 { next + 2 } else { h + 4 },
        tried == if f.line { step + 5 } else { step as int },
        skip == tried + 2,
        end == if f.line { skip + 7 } else { skip as int },
        hst == heads@[p.start as int],
        hst < EMIT_MAX,
        ret <= EMIT_MAX - 40,
        hit == ret + 2 + reset_insns(f.resets, 0).len() + 7,
        hit + 10 <= EMIT_MAX,
    ensures
        is@.len() == hit + 10,
        all_ok(is@, *p),
        is.low(),
        native_find_code(is@, *p, *f, FIND_TRIES, hs(heads@), find_lay(lv@, plans@, starts@), FindLay {
            r: ret as int,
            h: h as int,
            end: end as int,
            next: next as int,
            step: step as int,
            tried: tried as int,
            skip: skip as int,
        }),
        cert::lcert(
            is@,
            find_f(
                *p,
                lv@,
                plans@,
                lo@.len() as int,
                f.scan.run@.len() > 0,
                if f.scan.run@.len() > 0 { dsize(*run) } else { 0 },
                f.line,
                f.at_end,
                reset_insns(f.resets, 0).len() as int,
            ),
        ),
        aflags_ok(is@),
{
    let ghost gp = *p;
    proof {
        reveal(run_plan);
        super::super::fsim::lemma_reset_len(f.resets, 0);
    }
    let mut is = Ops::with_capacity(hit + 10);
    emit_driver(&mut is, p, f, lo, w, exit, run, h, next, step, tried, skip, end, hst, hit, Ghost(cc as int));
    let ghost s7 = is@;
    emit_blocks(&mut is, p, cc, lv, plans, heads, starts, ret);
    let ghost s8 = is@;
    emit_tail(&mut is, f.resets, Ghost(gp));
    proof {
        lemma_cover(is@, gp, f.resets);
        lemma_find_done(s7, s8, is@, gp, *f, cc as int, lv@, plans@, heads@, starts@, lo@, w@, exit, *run, h as int, next as int, step as int, tried as int, skip as int, end as int, hst as int, hit as int, ret as int);
    }
    is
}

/// A find program's layout, before any code is emitted: its skips
/// ([`find_of`]), class count, live blocks, the blocks' layouts, heads and
/// starts, the scan's vector constants and dispatch, and the driver's
/// labels. [`plan_find`] makes one; [`emit_find_planned`] emits it. The
/// code is `hit + 10` words.
pub(crate) struct FindPlan {
    f: Find,
    cc: usize,
    lv: Vec<bool>,
    plans: Vec<super::Plan>,
    heads: Vec<u32>,
    starts: Vec<usize>,
    lo: Vec<u8>,
    w: Vec<u8>,
    exit: bool,
    run: dispatch::Disp,
    h: usize,
    next: usize,
    step: usize,
    tried: usize,
    skip: usize,
    end: usize,
    hst: usize,
    hit: usize,
    ret: usize,
}

impl FindPlan {
    /// The words the planned code takes.
    pub(crate) fn words(&self, Ghost(p): Ghost<Program>) -> usize
        requires
            find_plan_ok(p, *self),
    {
        self.hit + 10
    }
}

/// `x` is [`plan_find`]'s layout of `p`.
pub(crate) closed spec fn find_plan_ok(p: Program, x: FindPlan) -> bool {
    &&& p.wf()
    &&& super::super::find_ok(p, x.f)
    &&& x.f.resets == (super::super::saves_all(p) & p.wmask_spec()) | 1
    &&& x.lv@.len() == p.blocks@.len()
    &&& super::closed(p, x.lv@)
    &&& x.lv@[p.start as int]
    &&& 1 <= x.cc <= 256
    &&& forall|c: int| 0 <= c < x.cc ==> super::super::templates::class_index(p, c)
    &&& forall|u: int| 0 <= u < 256 ==> (#[trigger] p.classes@[u] as int) < x.cc
    &&& super::laid(p, x.cc as int, x.lv@, x.plans@, x.heads@, x.starts@, p.blocks@.len() as int)
    &&& x.starts@[0] == if x.f.at_end { x.end + 2 } else { x.end + 1 }
    &&& x.starts@[p.blocks@.len() as int] == x.ret
    &&& run_plan(p, x.f.scan, x.cc as int, x.lo@, x.w@, x.exit, x.run)
    &&& x.h == if x.lo@.len() > 0 { 2 + 5 * x.lo@.len() + 11 } else { 2 }
    &&& x.next == x.h + 4 + (if x.f.scan.run@.len() > 0 { dsize(x.run) } else { 0 })
    &&& x.step == if x.f.scan.run@.len() > 0 { x.next + 2 } else { x.h + 4 }
    &&& x.tried == if x.f.line { x.step + 5 } else { x.step as int }
    &&& x.skip == x.tried + 2
    &&& x.end == if x.f.line { x.skip + 7 } else { x.skip as int }
    &&& x.hst == x.heads@[p.start as int]
    &&& x.hst < EMIT_MAX
    &&& x.ret <= EMIT_MAX - 40
    &&& x.hit == x.ret + 2 + reset_insns(x.f.resets, 0).len() + 7
    &&& x.hit + 10 <= EMIT_MAX
}

/// `p`'s find code's layout ([`FindPlan`]); `None` when the code would
/// pass [`EMIT_MAX`] words.
#[verifier::spinoff_prover]
pub(crate) fn plan_find(p: &Program) -> (r: Option<FindPlan>)
    requires
        p.wf(),
    ensures
        r matches Some(x) ==> find_plan_ok(*p, x),
{
    let ghost gp = *p;
    let f = find_of(p);
    let cc = super::class_count(p);
    let lv = live(p);
    let nb = p.blocks.len();
    let (lo, w, exit, run) = plan_run(p, &f.scan, cc);
    proof {
        reveal(run_plan);
    }
    let ghost sh = vshape(lo@, w@, exit);
    let nr = lo.len();
    let runs = f.scan.run.len() > 0;
    let h: usize = if nr > 0 {
        2 + 5 * nr + 11
    } else {
        2
    };
    let rd = if runs {
        dispatch::size(&run)
    } else {
        0
    };
    let next = h + 4 + rd;
    let step = if runs {
        next + 2
    } else {
        h + 4
    };
    let tried = if f.line {
        step + 5
    } else {
        step
    };
    let skip = tried + 2;
    let end = if f.line {
        skip + 7
    } else {
        skip
    };
    let s0 = if f.at_end {
        end + 2
    } else {
        end + 1
    };
    let (plans, heads, starts) = match layout(p, cc, &lv, s0) {
        Some(l) => l,
        None => return None,
    };
    let ret = starts[nb];
    let rs = reset_insns_exec(f.resets);
    proof {
        super::super::fsim::lemma_reset_len(f.resets, 0);
    }
    if ret > EMIT_MAX - 40 {
        return None;
    }
    let hit = ret + 2 + rs.len() + 7;
    let total = hit + 10;
    if total > EMIT_MAX {
        return None;
    }
    let hst = heads[p.start as usize] as usize;
    proof {
        super::lemma_starts(gp, cc as int, lv@, plans@, heads@, starts@, nb as int, p.start as int + 1, nb as int);
        super::lemma_starts(gp, cc as int, lv@, plans@, heads@, starts@, nb as int, 0, p.start as int);
        super::lemma_len_pos(gp, p.start as int, cc as int, plans@[p.start as int]);
    }
    Some(FindPlan { f, cc, lv, plans, heads, starts, lo, w, exit, run, h, next, step, tried, skip, end, hst, hit, ret })
}

/// `p`'s unanchored search as instructions (JF1), laid out as `x`: the
/// driver, the blocks
/// with the try's end as their return, the try's end and the returns,
/// with each block's first word (`u32::MAX` for a block no search enters),
/// the try's end and the try; `None` when the code would pass
/// [`EMIT_MAX`] words. The code meets `fsim::native_find_code` for `p`
/// and `find_of(p)`'s skips (JS3), every instruction is [`all_ok`] (JS7),
/// and the facts returned certify it (JS1, JS2).
#[verifier::spinoff_prover]
pub(crate) fn emit_find_planned(p: &Program, x: FindPlan) -> (r: Option<(Ops, Vec<u32>, usize, usize, Ghost<(Find, Seq<(int, int, int)>, FindLay, Seq<Facts>)>)>)
    requires
        p.wf(),
        find_plan_ok(*p, x),
    ensures
        r matches Some((is, heads, ret, tried, g)) ==> is@.len() <= EMIT_MAX && all_ok(is@, *p) && native_find_code(
            is@,
            *p,
            g@.0,
            FIND_TRIES,
            hs(heads@),
            g@.1,
            g@.2,
        ) && g@.2.r == ret as int && g@.2.tried == tried as int && cert::lcert(is@, g@.3) && aflags_ok(is@) && is.low(),
{
    let ghost gp = *p;
    let is = emit_find_code(p, &x.f, x.cc, &x.lv, &x.plans, &x.heads, &x.starts, &x.lo, &x.w, x.exit, &x.run, x.h, x.next, x.step, x.tried, x.skip, x.end, x.hst, x.hit, x.ret);
    let ghost fl = FindLay { r: x.ret as int, h: x.h as int, end: x.end as int, next: x.next as int, step: x.step as int, tried: x.tried as int, skip: x.skip as int };
    let ghost lay = find_lay(x.lv@, x.plans@, x.starts@);
    let ghost runs = x.f.scan.run@.len() > 0;
    let ghost fs = find_f(gp, x.lv@, x.plans@, x.lo@.len() as int, runs, if runs { dsize(x.run) } else { 0 }, x.f.line, x.f.at_end, reset_insns(x.f.resets, 0).len() as int);
    Some((is, x.heads, x.ret, x.tried, Ghost((x.f, lay, fl, fs))))
}

/// [`encode_find`] of `p`'s layout ([`plan_find`]), for the tests.
#[cfg(test)]
pub(crate) fn encode_find_of(p: &Program) -> (r: Option<(Vec<u32>, Vec<u32>, usize, usize, Ghost<(Seq<Insn>, Seq<Facts>, Find, Seq<(int, int, int)>, FindLay, Seq<Op>)>)>)
    requires
        p.wf(),
    ensures
        r matches Some((ws, heads, ret, tried, g)) ==> ws@.len() <= EMIT_MAX && super::super::check::cert(ws@, g@.0, g@.1)
            && native_find_code(g@.0, *p, g@.2, FIND_TRIES, hs(heads@), g@.3, g@.4) && g@.4.r == ret as int && g@.4.tried == tried as int
            && all_ok(g@.0, *p) && nwf_code(g@.5) && g@.0 == a64_placed(g@.5) && nflags_ok(g@.5)
            && regs::file_code(g@.5, regs::File::Lin) && regs::bases_code(g@.5)
            && regs::within_code(g@.5, p.width_spec() as int),
{
    match plan_find(p) {
        Some(x) => encode_find(p, x),
        None => None,
    }
}

/// `p`'s find code, laid out as `x`, as words ([`emit_find_planned`]): each
/// block's first word (`u32::MAX` for a block no search enters), the try's
/// end and the try. The words carry the checker's certificate (JS1, JS2)
/// and decode to code that meets `fsim::native_find_code` (JS3) and is
/// [`all_ok`] (JS7). That code is the operations the emitter built,
/// relinked (the ghost's last field, `op::link::relink`), placed: they are
/// `op::nwf_code` and keep the flags rule, so `op::lin`'s theorems hold of
/// them, and they are `op::x64::x64_code`, the code x86-64's placement
/// and theorems are proved for.
pub(crate) fn encode_find(p: &Program, x: FindPlan) -> (r: Option<(Vec<u32>, Vec<u32>, usize, usize, Ghost<(Seq<Insn>, Seq<Facts>, Find, Seq<(int, int, int)>, FindLay, Seq<Op>)>)>)
    requires
        p.wf(),
        find_plan_ok(*p, x),
    ensures
        r matches Some((ws, heads, ret, tried, g)) ==> ws@.len() <= EMIT_MAX && super::super::check::cert(ws@, g@.0, g@.1, p.width_spec())
            && native_find_code(g@.0, *p, g@.2, FIND_TRIES, hs(heads@), g@.3, g@.4) && g@.4.r == ret as int && g@.4.tried == tried as int
            && all_ok(g@.0, *p) && nwf_code(g@.5) && g@.0 == a64_placed(g@.5) && nflags_ok(g@.5)
            && regs::file_code(g@.5, regs::File::Lin) && regs::bases_code(g@.5)
            && regs::within_code(g@.5, p.width_spec() as int)
            && super::super::op::x64::x64_code(g@.5),
{
    let (is, heads, ret, tried, Ghost(g)) = match emit_find_planned(p, x) {
        Some(e) => e,
        None => return None,
    };
    let ws = is.words();
    proof {
        super::lemma_all_wf(is@, *p);
        cert::lemma_cert(ws@, is@, g.3, p.width_spec());
        is.lemma_ops();
        is.lemma_low();
        link::lemma_relink(is.ops(), is@);
        regs::lemma_placed_file(link::relink(is.ops()), is@, regs::File::Lin);
        regs::lemma_placed_bases(link::relink(is.ops()), is@);
        regs::lemma_placed_within(link::relink(is.ops()), is@, p.width_spec());
        super::super::op::x64::lemma_relink_low(is.ops(), is@);
        super::super::op::x64::lemma_relink_entry(is.ops());
        link::lemma_relink_into(is.ops(), is@, ws@, g.3, p.width_spec());
        super::super::op::x64::lemma_x64_code_of(link::relink(is.ops()), is@.len() as int);
    }
    Some((ws, heads, ret, tried, Ghost((is@, g.3, g.0, g.1, g.2, link::relink(is.ops())))))
}

/// [`encode_find`], and the x86-64 bytes of the same operations
/// (`op::x64::xbytes`, by `op::x64::xemit::emit_x64`): the bytes
/// `op::x64::lemma_x64_native_find` is about, for code meeting every
/// premise it names, with JS7 over them (`templates::xlowered`). `None`
/// as [`encode_find`] says, or when memory for the bytes cannot be had.
pub(crate) fn encode_find_x64(p: &Program, x: FindPlan) -> (r: Option<
    (Vec<u32>, Vec<u32>, usize, usize, Vec<u8>, Ghost<(Seq<Insn>, Seq<Facts>, Find, Seq<(int, int, int)>, FindLay, Seq<Op>)>),
>)
    requires
        p.wf(),
        find_plan_ok(*p, x),
    ensures
        r matches Some((ws, heads, ret, tried, xb, g)) ==> ws@.len() <= EMIT_MAX && super::super::check::cert(ws@, g@.0, g@.1, p.width_spec())
            && native_find_code(g@.0, *p, g@.2, FIND_TRIES, hs(heads@), g@.3, g@.4) && g@.4.r == ret as int && g@.4.tried == tried as int
            && all_ok(g@.0, *p) && nwf_code(g@.5) && g@.0 == a64_placed(g@.5) && nflags_ok(g@.5)
            && regs::file_code(g@.5, regs::File::Lin) && regs::bases_code(g@.5)
            && regs::within_code(g@.5, p.width_spec() as int)
            && super::super::op::x64::x64_code(g@.5) && super::super::templates::xlowered(g@.5, *p)
            && xb@ == super::super::op::x64::xbytes(g@.5),
{
    let (is, heads, ret, tried, Ghost(g)) = match emit_find_planned(p, x) {
        Some(e) => e,
        None => return None,
    };
    let ws = is.words();
    proof {
        super::lemma_encoded(*p, is, ws@, g.3);
        super::lemma_all_wf(is@, *p);
        super::super::templates::lemma_x64_lowered(link::relink(is.ops()), *p);
    }
    let xb = match super::super::op::x64::xemit::emit_x64(&is) {
        Some(b) => b,
        None => return None,
    };
    Some((ws, heads, ret, tried, xb, Ghost((is@, g.3, g.0, g.1, g.2, link::relink(is.ops())))))
}

/// [`encode_find_x64`] of `p`'s layout ([`plan_find`]), with the
/// operations the emitter built, for the tests.
#[cfg(test)]
pub(crate) fn encode_find_x64_of(p: &Program) -> Option<(Vec<u32>, Vec<u32>, Vec<u8>, Ops)> {
    let (ws, heads, _, _, xb, _) = encode_find_x64(p, plan_find(p)?)?;
    let (is, _, _, _, _) = emit_find_planned(p, plan_find(p)?)?;
    Some((ws, heads, xb, is))
}

} // verus!

#[cfg(test)]
mod tests {
    use super::super::super::{FIND_TRIES, a64, find_of, lower, lower_dense};

    /// The find emitter's words, heads, try's end and try are
    /// `a64::encode_find`'s for every one-pass and dense program in the
    /// corpus.
    #[test]
    fn emits_the_find_encoder_s_words() {
        let (mut n, mut most) = (0, 0);
        let mut same = |p: &super::Program, name: &str| {
            let Some((w, mut firsts)) = a64::encode_find(p, &find_of(p), FIND_TRIES) else {
                return;
            };
            let tried = firsts.pop().unwrap() as usize;
            let ret = firsts.pop().unwrap() as usize;
            let (e, eh, er, et, _) =
                super::encode_find_of(p).unwrap_or_else(|| panic!("{name}: emitter refused"));
            assert_eq!(eh, firsts, "{name}: heads");
            assert_eq!((er, et), (ret, tried), "{name}: try's end and try");
            assert_eq!(e, w, "{name}: words");
            n += 1;
            most = most.max(w.len());
        };
        super::super::super::tests::corpus(|re, _, name| {
            let Some(lin) = re.program().linear() else {
                return;
            };
            if let Some(op) = lin.onepass_table() {
                let p = lower(op).unwrap();
                same(&p, name);
            }
            let Some(built) = lin.regex() else { return };
            let Some(d) = super::super::super::super::dense::build(
                &built.hir,
                lin.facts.newline,
                lin.facts.synthetic,
            ) else {
                return;
            };
            for k in 0..12 {
                if let Some(p) = lower_dense(&d.fwd, k, d.newline) {
                    same(&p, &format!("{name} dense {k}"));
                }
            }
        });
        eprintln!("emitted {n} find programs as a64 does; the largest {most} words");
        assert!(n > 200, "{n} programs");
    }
}
