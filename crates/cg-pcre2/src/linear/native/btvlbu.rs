//! BT-vlb-u (#2005, verus/theorems/JIT-LOOK-vlbu.md): the guard a
//! variable-length lookbehind's `LookStart` (`btvlb::vstart_insns`) takes
//! with the bail class, so that its code, the code of
//! `btsim::nonutf(p)`, answers for a UTF program `p` too.
//!
//! In UTF mode the state model walks a variable-length lookbehind back
//! by characters (`spec_vlbu::vlb_walk`) and moves each retry a
//! character on (`spec_vlbu::vlb_next`). Over units below 0x80 a
//! character is a unit, so both are the walks outside UTF mode, which
//! the native code takes. The guard ([`vguard_insns`]) reads the units
//! they read and bails at one at or above 0x80:
//!
//! - the unit at the position, below the subject's end (a retry that
//!   moves onto the position reads it, with an empty length left, as in
//!   `(?<!(|l ))`), and at the subject's end it bails;
//! - every one of the `max` units before the position
//!   (`btlookn::wguard_insns`), and below `max` units it bails.
//!
//! Past the guard the template is `btvlb::vstart_insns`
//! ([`vstartu_insns`]). The guard bails rather than goes on where a
//! unit it must read is missing (the subject's end, a position below
//! `max`): the VM decides that attempt (the bail class's exit, status 3).
//! What the guard establishes ([`lemma_vguard_run`]) is the read set's
//! window, `spec_vlbu::vlb_window` (jit-utf's read set, BT-vlb-u part c).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btcert::{at_f, bd, hd, lctx, lok};
#[cfg(verus_keep_ghost)]
use super::btcheck::{Facts, Shape, sub};
#[cfg(verus_keep_ghost)]
use super::btlook::{kc, lbail, lpass};
#[cfg(verus_keep_ghost)]
use super::btlookn::{wguard_f, wguard_insns, wguard_len};
#[cfg(verus_keep_ghost)]
use super::btrun::{place, regs_ok};
#[cfg(verus_keep_ghost)]
use super::btsim::{BMem, Bm, b_to, b3_pc, exec_b, gset, lut_insns, ut_len};
use super::btvalidate::b_to_x;
#[cfg(verus_keep_ghost)]
use super::check::Insn;
use super::op::{Op, Ops};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
use crate::vm::exec::CodeUnit;
#[cfg(verus_keep_ghost)]
use crate::vm::prog::Program;
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{AttemptView, Config};

verus! {

// ---- The template ----

/// The guard at `g` of a variable-length lookbehind of at most `max`
/// units with the bail class, `n` classes:
///
/// - `add x15, x2, #0`, then [`gset`]'s unit test at the position: at
///   the subject's end to the stub, at a unit of the bail class to the
///   bail exit;
/// - `btlookn::wguard_insns` over the `max` units before the position,
///   to the stub below `max` units;
/// - a branch over the stub, and the stub, a branch to the bail class's
///   exit (`btsim::b3_pc`).
#[verifier::opaque]
pub(crate) open spec fn vguard_insns(g: int, max: u32, n: int) -> Seq<Insn> {
    let u = ut_len(gset(n), n, true);
    let w = g + 1 + u;
    let s = vg_stub(g, max as int, n);
    seq![Insn::AddImm { d: 15, n: 2, imm: 0 }] + lut_insns(g + 1, gset(n), n, true, s) + wguard_insns(w, max, n, s) + seq![
        b_to(s - 1, s + 1),
        b_to(s, b3_pc()),
    ]
}

/// Where [`vguard_insns`] at `g` has its stub.
pub(crate) open spec fn vg_stub(g: int, max: int, n: int) -> int {
    g + 2 + ut_len(gset(n), n, true) + wguard_len(max, n)
}

/// [`vguard_insns`]' words.
pub(crate) open spec fn vguard_len(max: int, n: int) -> int {
    3 + ut_len(gset(n), n, true) + wguard_len(max, n)
}

/// [`vguard_insns`] unfolded, and its parts' words.
pub(crate) proof fn lemma_vguard(g: int, max: u32, n: int)
    requires
        0 <= n,
    ensures
        ({
            let u = ut_len(gset(n), n, true);
            let s = vg_stub(g, max as int, n);
            &&& vguard_insns(g, max, n) == seq![Insn::AddImm { d: 15, n: 2, imm: 0 }] + lut_insns(
                g + 1,
                gset(n),
                n,
                true,
                s,
            ) + wguard_insns(g + 1 + u, max, n, s) + seq![b_to(s - 1, s + 1), b_to(s, b3_pc())]
            &&& lut_insns(g + 1, gset(n), n, true, s).len() == u
            &&& wguard_insns(g + 1 + u, max, n, s).len() == wguard_len(max as int, n)
            &&& 0 <= u
            &&& 2 <= wguard_len(max as int, n)
            &&& s == g + 1 + u + wguard_len(max as int, n) + 1
        }),
        vguard_insns(g, max, n).len() == vguard_len(max as int, n),
{
    reveal(vguard_insns);
    let u = ut_len(gset(n), n, true);
    let s = vg_stub(g, max as int, n);
    super::btlook::lemma_lut_len(g + 1, gset(n), n, true, s);
    super::btlookn::lemma_wguard(g + 1 + u, max, n, s);
    assert(0 <= u);
    assert((max as int) * u >= 0) by (nonlinear_arith)
        requires
            0 <= u,
            0 <= max,
    ;
}

/// The guarded `LookStart` at `q` ([`vguard_insns`], then
/// `btvlb::vstart_insns`): `btvlb::vbody_insns`' arm with the bail class.
/// Opaque, so that the proofs that unfold `btsim::body_insns` do not carry
/// the guard's length (headroom).
#[verifier::opaque]
pub(crate) open spec fn vstartu_insns(
    q: int,
    l: super::btsim::BtLay,
    ms: int,
    rs: int,
    min: u32,
    max: u32,
    no: int,
    next: int,
) -> Seq<Insn> {
    vguard_insns(q, max, l.ncl) + super::btvlb::vstart_insns(q + vguard_len(max as int, l.ncl), l, ms, rs, min, max, no, next)
}

/// [`vstartu_insns`]' words.
pub(crate) open spec fn vstartu_len(l: super::btsim::BtLay, max: u32) -> int {
    vguard_len(max as int, l.ncl) + super::btvlb::vstart_len(l)
}

pub(crate) proof fn lemma_vstartu_len(
    q: int,
    l: super::btsim::BtLay,
    ms: int,
    rs: int,
    min: u32,
    max: u32,
    no: int,
    next: int,
)
    requires
        0 <= l.ncl,
        0 <= super::btsim::nv(l),
    ensures
        vstartu_insns(q, l, ms, rs, min, max, no, next).len() == vstartu_len(l, max),
{
    reveal(vstartu_insns);
    lemma_vguard(q, max, l.ncl);
    super::btvlb::lemma_vstart_len(q + vguard_len(max as int, l.ncl), l, ms, rs, min, max, no, next);
}

// ---- The read set ----

/// The guard's passing ([`lemma_vguard_run`]: the unit at the position
/// and the `max` before it below 0x80) gives jit-utf's window
/// (`spec_vlbu::vlb_window`, BT-vlb-u part c), what the read set asks of
/// the `LookStart` (`btutf_vlb::reads_vlb`).
pub(crate) proof fn lemma_vguard_window(p: Program<u8>, v: AttemptView<u8>, c: Config)
    requires
        0 <= v.floor,
        0 <= c.pos < v.s.len(),
        crate::vm::spec_vlb::behind_max(p, c.pc) <= c.pos,
        v.s[c.pos] < 0x80,
        forall|j: int| c.pos - crate::vm::spec_vlb::behind_max(p, c.pc) <= j < c.pos ==> (#[trigger] v.s[j]) < 0x80,
    ensures
        crate::vm::spec_vlbu::vlb_window(p, v, c),
{
    let max = crate::vm::spec_vlb::behind_max(p, c.pc);
    let chars = crate::vm::spec_vlb::vlb_chars(v, c, max);
    assert(chars <= max);
    assert forall|j: int| c.pos - chars <= j < c.pos implies 0 <= j < v.s.len() && (#[trigger] v.s[j]).spec_value()
        < 0x80 by {
        assert(v.s[j] < 0x80);
    }
}

/// Where a variable-length lookbehind's step (`spec_vlb::vlb_step`) from
/// `c` over `st` with fuel `f` goes, as the native code's way stands for
/// it (`btnative::Nx`): past the step's fuel (`spec_vlb::vlb_cost`), a
/// head or backtracking; nowhere (`Bail`) where the step is `Stuck` or
/// the fuel short. The read set at the step (`btutf_vlb::reads_vlb`) asks
/// the reads there ([`lemma_vstart_reads`], [`lemma_vend_reads`]).
pub(crate) open spec fn vlb_nx(
    p: Program<u8>,
    v: AttemptView<u8>,
    c: Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
) -> super::btnative::Nx {
    let cost = crate::vm::spec_vlb::vlb_cost(p, c, st);
    if f >= cost {
        match crate::vm::spec_vlb::vlb_step(p, v, c, st) {
            crate::vm::spec::GroupNext::Go(n, s) => super::btnative::Nx::Head(n, s, (f - cost) as nat),
            crate::vm::spec::GroupNext::Back(s) => super::btnative::Nx::Back(s, (f - cost) as nat),
            crate::vm::spec::GroupNext::Stuck => super::btnative::Nx::Bail,
        }
    } else {
        super::btnative::Nx::Bail
    }
}

/// [`vlb_nx`] at a variable-length lookbehind's `LookStart` outside UTF
/// mode (`btvlb::lemma_vlb_step_start`), past its two steps' fuel.
pub(crate) proof fn lemma_vstart_nx(p: Program<u8>, v: AttemptView<u8>, cfg: Config, st: Seq<crate::vm::spec::ChoiceC>, f: nat)
    requires
        crate::vm::spec_vlb::look_v_at(p, cfg.pc),
        !p.utf,
        f >= 2,
    ensures
        ({
            let chars = crate::vm::spec_vlb::vlb_chars(v, cfg, crate::vm::spec_vlb::behind_max(p, cfg.pc));
            let min = crate::vm::spec_vlb::behind_min(p, cfg.pc);
            vlb_nx(p, v, cfg, st, f) == if chars < min {
                if p.insts@[cfg.pc]->LookStart_look.negated {
                    super::btnative::Nx::Head(
                        crate::vm::spec::moved(cfg, p.insts@[cfg.pc]->LookStart_end as int + 1, cfg.pos),
                        st,
                        (f - 2) as nat,
                    )
                } else {
                    super::btnative::Nx::Back(st, (f - 2) as nat)
                }
            } else {
                super::btnative::Nx::Head(
                    crate::vm::spec::moved(cfg, cfg.pc + 1, cfg.pos - chars),
                    crate::vm::spec_vlb::push_retry(
                        st.push(crate::vm::spec::ChoiceC::Mark(cfg, crate::vm::spec::MarkKind::Look)),
                        cfg,
                        cfg.pos - chars,
                        chars - min,
                    ),
                    (f - 2) as nat,
                )
            }
        }),
{
    super::btvlb::lemma_vlb_step_start(p, v, cfg, st);
    reveal(crate::vm::spec_vlb::vlb_extra);
    assert(crate::vm::spec_vlb::vlb_cost(p, cfg, st) == 2);
}

/// [`vlb_nx`] at a variable-length lookbehind's `LookEnd` whose mark is
/// the topmost (`t`): ended elsewhere than the mark's position, the
/// stack as it was past the walk's fuel; else the stack cut below the
/// mark, a negative one backtracking, a positive one on past the
/// `LookEnd` at the mark's position.
pub(crate) proof fn lemma_vend_nx(
    p: Program<u8>,
    v: AttemptView<u8>,
    cfg: Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
    t: int,
)
    requires
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is LookEnd,
        t == crate::vm::spec::top_mark(st, true),
        0 <= t < st.len(),
        st[t] is Mark,
        crate::vm::spec_vlb::look_v_at(p, st[t]->Mark_0.pc),
        p.insts@[st[t]->Mark_0.pc]->LookStart_end as int == cfg.pc,
    ensures
        ({
            let m = st[t]->Mark_0;
            let walked = crate::vm::spec_vlb::walked_c(p, st, t);
            vlb_nx(p, v, cfg, st, f) == if cfg.pos != m.pos {
                if f >= 1 + walked {
                    super::btnative::Nx::Back(st, (f - 1 - walked) as nat)
                } else {
                    super::btnative::Nx::Bail
                }
            } else if f >= 1 {
                if crate::vm::spec::mark_neg(p, m, crate::vm::spec::MarkKind::Look) {
                    super::btnative::Nx::Back(st.subrange(0, t), (f - 1) as nat)
                } else {
                    super::btnative::Nx::Head(crate::vm::spec::moved(cfg, cfg.pc + 1, m.pos), st.subrange(0, t), (f - 1) as nat)
                }
            } else {
                super::btnative::Nx::Bail
            }
        }),
{
    reveal(crate::vm::spec_vlb::vlb_step);
    reveal(crate::vm::spec_vlb::vlb_extra);
    assert(st[t] == crate::vm::spec::ChoiceC::Mark(st[t]->Mark_0, st[t]->Mark_1));
}

/// The read set at a variable-length lookbehind's `LookEnd`, its mark the
/// topmost (`spec::top_mark`, `t`): `btutf::reads_ascii` there is
/// `btutf::grp_next_reads`', whose group step and condition step are
/// `Stuck` (the mark is no `spec::look_g_at` lookaround's), so it is
/// `btutf_scs::reads_nsv`'s, whose non-atomic lookaround step is `Stuck`
/// too (the mark, no closed marker, is `spec_napl::top_open`'s, and no
/// `spec_napl::look_n_at` lookaround's) where the lookbehind's steps
/// ([`vlb_nx`] does not bail), so `btutf_vlb::reads_vlb`'s: the
/// `LookEnd` reads no unit, and the reads of where its step goes give it.
pub(crate) proof fn lemma_vend_reads(
    p: Program<u8>,
    v: AttemptView<u8>,
    cfg: Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
    t: int,
)
    requires
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is LookEnd,
        t == crate::vm::spec::top_mark(st, true),
        0 <= t < st.len(),
        st[t] is Mark,
        crate::vm::spec_vlb::look_v_at(p, st[t]->Mark_0.pc),
        !(vlb_nx(p, v, cfg, st, f) is Bail),
        super::btnative::nx_reads(p, v, vlb_nx(p, v, cfg, st, f)),
    ensures
        super::btutf::reads_ascii(p, v, cfg, st, f),
{
    crate::vm::spec_vlb::lemma_look_v_apart(p, st[t]->Mark_0.pc);
    if f == 0 {
        reveal_with_fuel(super::btutf::reads_ascii, 1);
    } else {
        super::btutf::lemma_grp_reads(p, v, cfg, st, f);
        assert(crate::vm::spec::group_step(p, v, cfg, st) is Stuck);
        assert(crate::vm::spec::cond_step(p, v, cfg, st) is Stuck);
        // BT-scs-u: the fall-through is `btutf_scs::reads_nsv`; at this
        // `LookEnd` the non-atomic lookaround step is `Stuck` (the mark is
        // `spec_napl::top_open`'s, no `look_n_at` one's) and the
        // lookbehind's is not, so it is `btutf_vlb::reads_vlb`.
        crate::vm::spec_napl::lemma_top_open_mark(st, true);
        reveal(crate::vm::spec_napl::napl_step);
        assert(crate::vm::spec_napl::napl_step(p, v, cfg, st) is Stuck);
        assert(!(crate::vm::spec_vlb::vlb_step(p, v, cfg, st) is Stuck));
        super::btutf_scs::lemma_reads_nsv_vstep(p, v, cfg, st, (f - 1) as nat);
        super::btutf_vlb::lemma_reads_vlb(p, v, cfg, st, (f - 1) as nat);
        assert(!crate::vm::spec_vlb::look_v_at(p, cfg.pc));
    }
}

/// The read set at a variable-length lookbehind's `LookStart` with its
/// window below 0x80 (`spec_vlbu::vlb_window`): `btutf::reads_ascii`
/// there, which is `btutf::reads_grp`'s, is `btutfg::grp_back`'s (its
/// group step and condition step are `Stuck`:
/// `spec_vlb::lemma_look_v_apart`), the `max` units before the position
/// below 0x80 with `max` above the floor, and `btutf_vlb::reads_vlb`'s:
/// the window, and the reads of where the step goes ([`vlb_nx`]).
pub(crate) proof fn lemma_vstart_reads(p: Program<u8>, v: AttemptView<u8>, cfg: Config, st: Seq<crate::vm::spec::ChoiceC>, f: nat)
    requires
        crate::vm::spec_vlb::look_v_at(p, cfg.pc),
        0 <= v.floor,
        0 <= cfg.pos,
        crate::vm::spec_vlbu::vlb_window(p, v, cfg),
        super::btnative::nx_reads(p, v, vlb_nx(p, v, cfg, st, f)),
    ensures
        super::btutf::reads_ascii(p, v, cfg, st, f),
{
    crate::vm::spec_vlb::lemma_look_v_apart(p, cfg.pc);
    if f == 0 {
        reveal_with_fuel(super::btutf::reads_ascii, 1);
    } else {
        super::btutf::lemma_grp_reads(p, v, cfg, st, f);
        let max = crate::vm::spec_vlb::behind_max(p, cfg.pc);
        assert(crate::vm::spec::group_step(p, v, cfg, st) is Stuck);
        assert(crate::vm::spec::cond_step(p, v, cfg, st) is Stuck);
        assert(super::btutfg::grp_back(p, v, cfg)) by {
            if cfg.pos - v.floor >= max {
                assert(crate::vm::spec_vlb::vlb_chars(v, cfg, max) == max);
                assert forall|j: int| cfg.pos - max <= j < cfg.pos implies (#[trigger] v.s[j]) < 0x80 by {
                    assert(v.s[j].spec_value() < 0x80);
                }
            }
        }
        // BT-scs-u: the fall-through is `btutf_scs::reads_nsv`; at this
        // `LookStart` (no `look_n_at` one's) the non-atomic lookaround step
        // is `Stuck` and the lookbehind's is not, so it is
        // `btutf_vlb::reads_vlb`.
        reveal(crate::vm::spec_napl::napl_step);
        reveal(crate::vm::spec_vlb::vlb_step);
        super::btutf_scs::lemma_reads_nsv_vstep(p, v, cfg, st, (f - 1) as nat);
        super::btutf_vlb::lemma_reads_vlb(p, v, cfg, st, (f - 1) as nat);
        reveal(crate::vm::spec_vlb::vlb_extra);
    }
}

/// Where backtracking onto a retry frame (`spec_vlb::retry_step`) with
/// fuel `f` goes, as the native code's way stands for it: a head or
/// backtracking with one less; nowhere where it is `Stuck`.
pub(crate) open spec fn retry_nx(p: Program<u8>, v: AttemptView<u8>, st: Seq<crate::vm::spec::ChoiceC>, f: nat) -> super::btnative::Nx {
    match crate::vm::spec_vlb::retry_step(p, v, st.last()->Rep_0, st.last()->Rep_1, st.drop_last()) {
        crate::vm::spec::GroupNext::Go(n, s) => super::btnative::Nx::Head(n, s, (f - 1) as nat),
        crate::vm::spec::GroupNext::Back(s) => super::btnative::Nx::Back(s, (f - 1) as nat),
        crate::vm::spec::GroupNext::Stuck => super::btnative::Nx::Bail,
    }
}

/// The read set backtracking onto a retry frame (`btutf::reads_back`'s
/// retry arm, BT-vlb-u part c): the retry reads no unit, so the reads of
/// where it goes ([`retry_nx`]) give it.
pub(crate) proof fn lemma_retry_reads(p: Program<u8>, v: AttemptView<u8>, st: Seq<crate::vm::spec::ChoiceC>, f: nat)
    requires
        st.len() > 0,
        st.last() is Rep,
        crate::vm::spec_vlb::retry_x(p, st.last()->Rep_0),
        f >= 1,
        super::btnative::nx_reads(p, v, retry_nx(p, v, st, f)),
    ensures
        super::btutf::reads_back(p, v, st, f),
{
    super::btutf::lemma_reads_back(p, v, st, f);
    assert(st.last() == crate::vm::spec::ChoiceC::Rep(st.last()->Rep_0, st.last()->Rep_1));
}

/// The read set backtracking onto a variable-length lookbehind's mark
/// (`btutf::reads_back`'s `Mark` arm, which admits `spec_vlb::look_v_at`
/// since BT-vlb-u part c): a negative one's reads past its `LookEnd`, a
/// positive one's those of backtracking below it.
pub(crate) proof fn lemma_vmark_reads(
    p: Program<u8>,
    v: AttemptView<u8>,
    rest: Seq<crate::vm::spec::ChoiceC>,
    y: Config,
    kind: crate::vm::spec::MarkKind,
    f: nat,
)
    requires
        crate::vm::spec_vlb::look_v_at(p, y.pc),
        kind is Look,
        !crate::vm::spec::mark_cond(p, y, kind),
    ensures
        super::btutf::reads_back(p, v, rest.push(crate::vm::spec::ChoiceC::Mark(y, kind)), f) == if crate::vm::spec::mark_neg(
            p,
            y,
            kind,
        ) {
            super::btutf::reads_ascii(p, v, crate::vm::spec::moved(y, p.insts@[y.pc]->end as int + 1, y.pos), rest, f)
        } else if f == 0 {
            true
        } else {
            super::btutf::reads_back(p, v, rest, (f - 1) as nat)
        },
{
    super::btutf::lemma_mark_reads(p, v, rest, y, kind, f);
}

// ---- The builder ----

/// [`gset`]'s unit test, the one-set list `btvalidate::lunits_b` takes.
/// (A `Vec::new` and a `push`, which Verus specifies, as
/// `btwide::wide_members_x`.)
#[allow(clippy::vec_init_then_push)]
fn gset1_x(n: u32) -> (r: Vec<Vec<bool>>)
    requires
        1 <= n <= 256,
    ensures
        super::btvalidate::sets_view(r) == seq![gset(n as int)],
        r@.len() == 1,
        r@[0]@.len() == n,
{
    let g = super::btvalidate::gset_x(n);
    let mut v: Vec<Vec<bool>> = Vec::new();
    v.push(g);
    assert(super::btvalidate::sets_view(v) =~= seq![gset(n as int)]);
    v
}

/// One unit test is a one-set list's.
proof fn lemma_lunits1(q: int, n: int, fail: int)
    requires
        0 <= n,
    ensures
        super::btsim::lunits_insns(q, seq![gset(n)], 0, n, true, fail) == lut_insns(q, gset(n), n, true, fail),
{
    let t = lut_insns(q, gset(n), n, true, fail);
    assert(super::btsim::lunits_insns(q + t.len(), seq![gset(n)], 1, n, true, fail) == Seq::<Insn>::empty());
    assert(super::btsim::lunits_insns(q, seq![gset(n)], 0, n, true, fail) =~= t);
}

/// `btlookn::gsets`, built.
fn gsets_x(len: u32, n: u32) -> (r: Vec<Vec<bool>>)
    requires
        1 <= n <= 256,
        len <= super::btlookn::LOOKN_MAX,
    ensures
        super::btvalidate::sets_view(r) == super::btlookn::gsets(len as int, n as int),
        r@.len() == len,
        forall|j: int| 0 <= j < r@.len() ==> (#[trigger] r@[j])@.len() == n,
{
    let mut v: Vec<Vec<bool>> = Vec::new();
    let mut j: u32 = 0;
    while j < len
        invariant
            1 <= n <= 256,
            j <= len,
            v@.len() == j,
            forall|i: int| 0 <= i < j ==> (#[trigger] v@[i])@ == gset(n as int),
        decreases len - j,
    {
        let g = super::btvalidate::gset_x(n);
        v.push(g);
        j += 1;
    }
    assert(super::btvalidate::sets_view(v) =~= super::btlookn::gsets(len as int, n as int));
    v
}

/// Appends [`vguard_insns`] at `g` to `out`.
pub(crate) fn vguard_b(out: &mut Ops, g: usize, max: u32, n: u32)
    requires
        1 <= n <= 256,
        max <= super::btlookn::LOOKN_MAX,
        g < 0x0800_1000,
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + vguard_insns(g as int, max, n as int),
{
    let ghost start = old(out)@;
    let gs = gset1_x(n);
    let ws = gsets_x(max, n);
    let mut t: Ops = Ops::new();
    super::btvalidate::lunits_b(&mut t, 0, &gs, n, true, 0);
    let u = t.len();
    let mut t2: Ops = Ops::new();
    super::btvalidate::lunits_b(&mut t2, 0, &ws, n, true, 0);
    let wu = t2.len();
    proof {
        lemma_lunits1(0, n as int, 0);
        super::btlook::lemma_lut_len(0, gset(n as int), n as int, true, 0);
        assert(u as int == ut_len(gset(n as int), n as int, true));
        super::btlookn::lemma_wguard(0, max, n as int, 0);
        super::btlook::lemma_lunits_len(0, super::btlookn::gsets(max as int, n as int), 0, n as int, true, 0);
        super::btlook::lemma_lunits_len(1, super::btlookn::gsets(max as int, n as int), 0, n as int, true, 0);
        assert(wu as int + 2 == wguard_len(max as int, n as int));
    }
    let wl = wu + 2;
    let s = g + 2 + u + wl;
    assert(s as int == vg_stub(g as int, max as int, n as int));
    out.push(Op::AddImm { d: 15, n: 2, imm: 0 });
    let ghost a = out@;
    super::btvalidate::lunits_b(out, g + 1, &gs, n, true, s);
    proof {
        lemma_lunits1(g as int + 1, n as int, s as int);
    }
    let ghost b = out@;
    // The wide guard (`btlookn::wguard_insns`).
    out.push(Op::SubImm { d: 15, n: 2, imm: max });
    super::btvalidate::lunits_b(out, g + 2 + u, &ws, n, true, s);
    out.push(Op::SubImm { d: 15, n: 2, imm: max });
    proof {
        super::btlookn::lemma_wguard(g as int + 1 + u as int, max, n as int, s as int);
    }
    out.push(b_to_x(s - 1, s + 1));
    out.push(b_to_x(s, 6));
    proof {
        lemma_vguard(g as int, max, n as int);
    }
    assert(out@ =~= start + vguard_insns(g as int, max, n as int));
}

/// [`vguard_len`], computed, and whether it is at most 0x800 (what
/// `btvlb::v_ok` asks with the bail class, so that a guarded `LookStart`
/// stays within 0x1000 words).
pub(crate) fn vguard_len_x(max: u32, n: u32) -> (r: usize)
    requires
        1 <= n <= 256,
        max <= super::btlookn::LOOKN_MAX,
    ensures
        r as int == vguard_len(max as int, n as int),
{
    let mut t: Ops = Ops::new();
    vguard_b(&mut t, 0, max, n);
    proof {
        lemma_vguard(0, max, n as int);
    }
    t.len()
}

// ---- The certificate (JS1, JS2) ----

/// [`vguard_insns`]' facts: `btcert::bd` at the move, the unit test's
/// ([`btcert::lut_f`](super::btcert::lut_f)), the wide guard's, `bd` at
/// the branch over the stub, `btcert::hd` at the stub (every way there is
/// a unit test's to it).
pub(crate) open spec fn vguard_f(max: int, n: int) -> Seq<Facts> {
    seq![bd()] + super::btcert::lut_f(gset(n), n, true, bd()) + wguard_f(max, n, true) + seq![bd(), hd()]
}

/// [`vguard_f`]'s length is [`vguard_insns`]'.
pub(crate) proof fn lemma_vguard_f_len(max: u32, n: int)
    requires
        1 <= n,
    ensures
        vguard_f(max as int, n).len() == vguard_len(max as int, n),
        vguard_f(max as int, n)[0] == bd(),
{
    lemma_vguard(0, max, n);
    super::btcert::lemma_lut_f(gset(n), n, true, bd());
    super::btlookn::lemma_wguard_f_len(0, max, n, 0);
}

/// [`vguard_insns`] at `g` with [`vguard_f`]'s facts is certified, given a
/// body's facts after it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_vguard_cert(is: Seq<Insn>, fs: Seq<Facts>, sh: Shape, l: super::btsim::BtLay, g: int, max: u32)
    requires
        lctx(is, fs, sh, l),
        l.bail,
        max < 0x1000,
        8 <= g,
        at_code(is, g, vguard_insns(g, max, l.ncl)),
        at_f(fs, g, vguard_f(max as int, l.ncl)),
        g + vguard_len(max as int, l.ncl) < fs.len(),
        sub(fs[g + vguard_len(max as int, l.ncl)], bd()),
    ensures
        forall|x: int| g <= x < g + vguard_len(max as int, l.ncl) ==> #[trigger] lok(is, fs, sh, x),
{
    let n = l.ncl;
    let u = ut_len(gset(n), n, true);
    let wl = wguard_len(max as int, n);
    let s = vg_stub(g, max as int, n);
    let w = g + 1 + u;
    lemma_vguard(g, max, n);
    lemma_vguard_f_len(max, n);
    super::btlookn::lemma_wguard_f_len(w, max, n, s);
    super::btcert::lemma_lut_f(gset(n), n, true, bd());
    let a = seq![Insn::AddImm { d: 15, n: 2, imm: 0 }];
    let t = lut_insns(g + 1, gset(n), n, true, s);
    let wg = wguard_insns(w, max, n, s);
    let e = seq![b_to(s - 1, s + 1), b_to(s, b3_pc())];
    let fa = seq![bd()];
    let ft = super::btcert::lut_f(gset(n), n, true, bd());
    let fw = wguard_f(max as int, n, true);
    let fe = seq![bd(), hd()];
    lemma_at_code_split(is, g, a + t + wg, e);
    lemma_at_code_split(is, g, a + t, wg);
    lemma_at_code_split(is, g, a, t);
    super::btcert::lemma_at_f_split(fs, g, fa + ft + fw, fe);
    super::btcert::lemma_at_f_split(fs, g, fa + ft, fw);
    super::btcert::lemma_at_f_split(fs, g, fa, ft);
    assert(fs[s] == hd()) by {
        assert(fs[s - 1 + 1] == fe[1]);
    }
    assert(fs[s - 1] == bd()) by {
        assert(fs[s - 1 + 0] == fe[0]);
    }
    assert(fs[w + 0] == fw[0]);
    assert(fs[g + 1 + 0] == ft[0]);
    // The unit test, its fail the stub.
    super::btcert::lemma_lut(is, fs, sh, l, g + 1, gset(n), n, true, s);
    // The wide guard, its `no` the stub.
    super::btlookn::lemma_wguard_cert(is, fs, sh, l, w, max, s);
    // The move, the branch over the stub, the stub.
    super::btrun::lemma_at(is, g, a, 0);
    super::btrun::lemma_at(is, s - 1, e, 0);
    super::btrun::lemma_at(is, s - 1, e, 1);
    super::btcert::lemma_br(s - 1, s + 1);
    super::btcert::lemma_br(s, b3_pc());
    assert(fs[g + 0] == fa[0]);
    assert(lok(is, fs, sh, g)) by {
        assert(fs[g + 1] == ft[0]);
    }
    assert(lok(is, fs, sh, s - 1)) by {
        assert(s + 1 == g + vguard_len(max as int, n));
    }
    assert(lok(is, fs, sh, s));
    assert forall|x: int| g <= x < g + vguard_len(max as int, l.ncl) implies #[trigger] lok(is, fs, sh, x) by {
        if x == g {
        } else if x < w {
        } else if x < s - 1 {
        } else if x == s - 1 {
        } else {
            assert(x == s);
        }
    }
}

// ---- The flags rule ----

/// [`vguard_insns`] keeps the flags rule, given the word past it a
/// [`lab`](super::emit::flags::lab); its stub is one.
pub(crate) proof fn lemma_vguard_flags(is: Seq<Insn>, g: int, max: u32, n: int)
    requires
        super::btemit::flags::bx(is),
        0 <= n,
        0 <= g,
        at_code(is, g, vguard_insns(g, max, n)),
        super::emit::flags::lab(is, g + vguard_len(max as int, n)),
    ensures
        super::op::aflags_in(is, g, g + vguard_len(max as int, n)),
        super::emit::flags::lab(is, g),
{
    let u = ut_len(gset(n), n, true);
    let s = vg_stub(g, max as int, n);
    let w = g + 1 + u;
    lemma_vguard(g, max, n);
    let a = seq![Insn::AddImm { d: 15, n: 2, imm: 0 }];
    let t = lut_insns(g + 1, gset(n), n, true, s);
    let wg = wguard_insns(w, max, n, s);
    let e = seq![b_to(s - 1, s + 1), b_to(s, b3_pc())];
    let all = vguard_insns(g, max, n);
    assert(all == a + t + wg + e);
    super::emit::flags::lemma_at_sub(is, g, all, 0, a);
    super::emit::flags::lemma_at_sub(is, g, all, 1, t);
    super::emit::flags::lemma_at_sub(is, g, all, 1 + u, wg);
    super::emit::flags::lemma_at_sub(is, g, all, s - 1 - g, e);
    // The stub is a label: the branch over it lands nowhere else.
    super::emit::flags::lemma_at(is, s - 1, e, s);
    assert(super::emit::flags::lab(is, s));
    lemma_lunits1(g + 1, n, s);
    super::btemit::flags::lemma_lunits(is, g + 1, seq![gset(n)], 0, n, true, s);
    super::btlookn::lemma_wguard_flags(is, w, max, n, s);
    super::emit::flags::lemma_at(is, g, a, g);
    assert forall|x: int| s - 1 <= x < s + 1 implies #[trigger] super::op::aflag_at(is, x) by {
        super::emit::flags::lemma_at(is, s - 1, e, x);
        super::btcert::lemma_br(x, s + 1);
        super::btcert::lemma_br(x, b3_pc());
    }
    assert(super::op::aflags_in(is, g, g + 1)) by {
        assert forall|x: int| g <= x < g + 1 implies #[trigger] super::op::aflag_at(is, x) by {
            assert(x == g);
        }
    }
    assert(super::op::aflags_in(is, s - 1, s + 1));
    super::emit::flags::lemma_in_cat(is, g, g + 1, w);
    super::emit::flags::lemma_in_cat(is, g, w, s - 1);
    super::emit::flags::lemma_in_cat(is, g, s - 1, s + 1);
}

// ---- What a pattern puts in the words (JS7) ----

/// [`vguard_insns`]' words are lowered: a move, unit tests, the wide
/// guard's, two branches.
pub(crate) proof fn lemma_vguard_lowered(g: int, max: u32, n: int, c: super::btenc::Ctx)
    requires
        1 <= n <= c.classes,
        n <= 256,
    ensures
        super::btlowered::lowered(vguard_insns(g, max, n), c),
{
    let u = ut_len(gset(n), n, true);
    let s = vg_stub(g, max as int, n);
    let w = g + 1 + u;
    lemma_vguard(g, max, n);
    let a = seq![Insn::AddImm { d: 15, n: 2, imm: 0 }];
    let t = lut_insns(g + 1, gset(n), n, true, s);
    let wg = wguard_insns(w, max, n, s);
    let e = seq![b_to(s - 1, s + 1), b_to(s, b3_pc())];
    assert(super::btlowered::lowered(a, c));
    lemma_lunits1(g + 1, n, s);
    super::btlowered::lemma_lunits(g + 1, seq![gset(n)], 0, n, true, s, c);
    super::btlookn::lemma_wguard_lowered(w, max, n, s, c);
    assert(super::btlowered::lowered(e, c));
    super::btlowered::lemma_cat(a, t, c);
    super::btlowered::lemma_cat(a + t, wg, c);
    super::btlowered::lemma_cat(a + t + wg, e, c);
}

/// A state `c` that is `c_` past a head's charge but for what the guard
/// writes (`btlook::kc`) has `btnative::at_body`'s facts but its place.
pub(crate) proof fn lemma_kc_body(
    c: Bm,
    c_: Bm,
    mem: BMem,
    p: Program<u8>,
    l: super::btsim::BtLay,
    v: AttemptView<u8>,
    cfg: Config,
    st: Seq<crate::vm::spec::ChoiceC>,
    f: nat,
)
    requires
        super::btnative::at_body(c_, mem, p, l, v, cfg, st, f),
        kc(c, c_),
    ensures
        super::btnative::rel_core(c, mem, p, l, v, st),
        0 <= cfg.pc < p.insts@.len(),
        c.m.x[2] == cfg.pos,
        0 <= cfg.pos <= v.s.len(),
        super::btrun::vars_enc(c.blk, l, cfg),
        super::check::w32(c.m.x[8]) + l.pre[cfg.pc] <= f,
        c.blk == c_.blk,
        c.fr == c_.fr,
{
    assert(c.m.x[1] == c_.m.x[1]);
    assert(c.m.x[2] == c_.m.x[2]);
    assert(c.m.x[4] == c_.m.x[4]);
    assert(c.m.x[6] == c_.m.x[6]);
    assert(c.m.x[7] == c_.m.x[7]);
    assert(c.m.x[8] == c_.m.x[8]);
}

// ---- The guarded `LookStart` ([`vstartu_insns`]) ----

/// [`vstartu_insns`]' facts: the guard's, then `btvlb::vstart_f`.
pub(crate) open spec fn vstartu_f(l: super::btsim::BtLay, max: u32) -> Seq<Facts> {
    vguard_f(max as int, l.ncl) + super::btvlb::vstart_f(l)
}

/// [`vstartu_f`]'s length is the template's; it starts with `bd`.
pub(crate) proof fn lemma_vstartu_f_len(l: super::btsim::BtLay, max: u32)
    requires
        1 <= l.ncl,
        0 <= super::btsim::nv(l),
    ensures
        vstartu_f(l, max).len() == vstartu_len(l, max),
        vstartu_f(l, max)[0] == bd(),
{
    lemma_vguard_f_len(max, l.ncl);
    super::btvlb::lemma_vstart_f_len(l);
}

/// [`vstartu_insns`] at `q` is certified from [`vstartu_f`], given `hd` at
/// `next` and `no`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_vstartu_cert(
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    l: super::btsim::BtLay,
    q: int,
    ms: int,
    rs_: int,
    min: u32,
    max: u32,
    no: int,
    next: int,
)
    requires
        lctx(is, fs, sh, l),
        l.bail,
        8 <= q,
        q + vstartu_len(l, max) <= is.len(),
        0 <= ms < 0x100,
        0 <= rs_ < 0x100,
        min < 0x1000,
        max < 0x1000,
        0 <= next < is.len(),
        0 <= no < is.len(),
        fs[next] == hd(),
        fs[no] == hd(),
        at_code(is, q, vstartu_insns(q, l, ms, rs_, min, max, no, next)),
        at_f(fs, q, vstartu_f(l, max)),
    ensures
        forall|x: int| q <= x < q + vstartu_len(l, max) ==> #[trigger] lok(is, fs, sh, x),
{
    reveal(vstartu_insns);
    let n = l.ncl;
    let gl = vguard_len(max as int, n);
    let g = vguard_insns(q, max, n);
    let v = super::btvlb::vstart_insns(q + gl, l, ms, rs_, min, max, no, next);
    lemma_vguard(q, max, n);
    lemma_vguard_f_len(max, n);
    super::btvlb::lemma_vstart_len(q + gl, l, ms, rs_, min, max, no, next);
    super::btvlb::lemma_vstart_f_len(l);
    lemma_at_code_split(is, q, g, v);
    super::btcert::lemma_at_f_split(fs, q, vguard_f(max as int, n), super::btvlb::vstart_f(l));
    assert(fs[q + gl] == bd()) by {
        assert(fs[q + gl + 0] == super::btvlb::vstart_f(l)[0]);
        assert(super::btvlb::vstart_f(l)[0] == bd());
    }
    lemma_vguard_cert(is, fs, sh, l, q, max);
    super::btvlb::lemma_vstart_cert(is, fs, sh, l, q + gl, ms, rs_, min, max, no, next);
}

/// [`vstartu_insns`] at `q` keeps the flags rule, `next` and `no`
/// [`lab`](super::emit::flags::lab)s.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_vstartu_flags(
    is: Seq<Insn>,
    l: super::btsim::BtLay,
    q: int,
    ms: int,
    rs_: int,
    min: u32,
    max: u32,
    no: int,
    next: int,
)
    requires
        super::btemit::flags::bx(is),
        1 <= super::btsim::nv(l),
        0 <= l.ncl,
        at_code(is, q, vstartu_insns(q, l, ms, rs_, min, max, no, next)),
        super::emit::flags::lab(is, next),
        super::emit::flags::lab(is, no),
        0 <= q,
    ensures
        super::op::aflags_in(is, q, q + vstartu_len(l, max)),
        super::emit::flags::lab(is, q),
{
    reveal(vstartu_insns);
    let n = l.ncl;
    let gl = vguard_len(max as int, n);
    let g = vguard_insns(q, max, n);
    let v = super::btvlb::vstart_insns(q + gl, l, ms, rs_, min, max, no, next);
    lemma_vguard(q, max, n);
    super::btvlb::lemma_vstart_len(q + gl, l, ms, rs_, min, max, no, next);
    lemma_at_code_split(is, q, g, v);
    super::btvlb::lemma_vstart_flags(is, l, q + gl, ms, rs_, min, max, no, next);
    lemma_vguard_flags(is, q, max, n);
    super::emit::flags::lemma_in_cat(is, q, q + gl, q + gl + super::btvlb::vstart_len(l));
}

/// [`vstartu_insns`] is `btlowered::lowered`.
pub(crate) proof fn lemma_vstartu_lowered(
    q: int,
    l: super::btsim::BtLay,
    ms: int,
    rs_: int,
    min: u32,
    max: u32,
    no: int,
    next: int,
)
    requires
        0 <= ms < super::btsim::nsites(l),
        0 <= rs_ < super::btsim::nsites(l),
        super::btsim::nsites(l) <= 1023,
        1 <= l.ncl <= 256,
    ensures
        super::btlowered::lowered(vstartu_insns(q, l, ms, rs_, min, max, no, next), super::btlowered::cx(l)),
{
    reveal(vstartu_insns);
    let c = super::btlowered::cx(l);
    let gl = vguard_len(max as int, l.ncl);
    lemma_vguard_lowered(q, max, l.ncl, c);
    super::btvlb::lemma_vstart_lowered(q + gl, l, ms, rs_, min, max, no, next);
    super::btlowered::lemma_cat(vguard_insns(q, max, l.ncl), super::btvlb::vstart_insns(q + gl, l, ms, rs_, min, max, no, next), c);
}

/// Appends [`vstartu_insns`] at `q` to `out`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn vstartu_b(
    out: &mut Ops,
    q: usize,
    l: &super::btvalidate::BtLayout,
    ms: u32,
    rs: u32,
    min: u32,
    max: u32,
    no: usize,
    next: usize,
)
    requires
        q < 0x0800_0008,
        no < 0x1000_0000,
        next < 0x1000_0000,
        min < 0x1000,
        max <= super::btlookn::LOOKN_MAX,
        1 <= l.ncl <= 256,
        vguard_len(max as int, l.ncl as int) <= 0x800,
        super::btvlb::bld_pre(l),
        old(out).low(),
    ensures
        final(out).low(),
        final(out)@ == old(out)@ + vstartu_insns(q as int, l.lay(), ms as int, rs as int, min, max, no as int, next as int),
{
    let ghost start = old(out)@;
    let gl = vguard_len_x(max, l.ncl);
    assert(l.lay().ncl == l.ncl as int);
    vguard_b(out, q, max, l.ncl);
    let ghost a = out@;
    super::btvlb::vstart_b(out, q + gl, l, ms, rs, min, max, no, next);
    proof {
        reveal(vstartu_insns);
    }
    assert(out@ =~= start + vstartu_insns(q as int, l.lay(), ms as int, rs as int, min, max, no as int, next as int));
}

// ---- The run (JS3') ----

/// The guard at `g` ([`vguard_insns`]) run from `c`: to the bail class's
/// exit, or past the guard, the cursor anywhere, with the position below
/// the subject's end, at least `max` units, and the unit at it and the
/// `max` before it of no bail class.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_vguard_run(is: Seq<Insn>, c: Bm, mem: BMem, n: int, max: u32, g: int) -> (r: (nat, Bm))
    requires
        at_code(is, g, vguard_insns(g, max, n)),
        c.m.pc == g,
        regs_ok(c.m),
        c.m.x[1] == mem.subj.len(),
        c.m.x[1] < 0x8000_0000_0000_0000,
        c.m.x[2] <= c.m.x[1],
        mem.cls.len() == 256,
        forall|u: int| 0 <= u < 256 ==> (#[trigger] mem.cls[u] as int) < n,
        2 <= n <= 256,
        1 <= max < 0x1000,
        place(g),
        place(g + vguard_len(max as int, n)),
    ensures
        r.0 >= 1,
        exec_b(is, c, mem, r.0) == Some(r.1),
        kc(r.1, c),
        r.1.m.pc == b3_pc() || r.1.m.pc == g + vguard_len(max as int, n),
        r.1.m.pc != b3_pc() ==> {
            &&& r.1.m.pc == g + vguard_len(max as int, n)
            &&& max <= c.m.x[2] < c.m.x[1]
            &&& forall|i: int| c.m.x[2] - max <= i <= c.m.x[2] ==> #[trigger] mem.cls[mem.subj[i] as int] as int != n - 1
        },
{
    let x2 = c.m.x[2];
    let u = ut_len(gset(n), n, true);
    let s = vg_stub(g, max as int, n);
    let w = g + 1 + u;
    let wl = wguard_len(max as int, n);
    lemma_vguard(g, max, n);
    let a = seq![Insn::AddImm { d: 15, n: 2, imm: 0 }];
    let t = lut_insns(g + 1, gset(n), n, true, s);
    let wg = wguard_insns(w, max, n, s);
    let e = seq![b_to(s - 1, s + 1), b_to(s, b3_pc())];
    lemma_at_code_split(is, g, a + t + wg, e);
    lemma_at_code_split(is, g, a + t, wg);
    lemma_at_code_split(is, g, a, t);
    assert(place(s - 1) && place(s) && place(s + 1) && place(w) && place(g + 1));
    assert(place(b3_pc()));
    // The move.
    super::btrun::lemma_at(is, g, a, 0);
    super::btref::lemma_s_addimm(is, c, mem, 15, 2, 0);
    let c1 = exec_b(is, c, mem, 1)->0;
    vstd::arithmetic::div_mod::lemma_small_mod(x2 as nat, super::check::m64() as nat);
    assert(c1.m.x[15] == x2);
    assert(kc(c1, c));
    // The unit test at the position.
    assert(gset(n).len() == n);
    assert(!gset(n)[n - 1]);
    super::btlook::lemma_lut(is, c1, mem, g + 1, gset(n), n, true, s);
    if lbail(c1, mem, n, true) {
        let j = choose|j: nat| #[trigger] exec_b(is, c1, mem, j) matches Some(d) && d.m.pc == b3_pc() && kc(d, c1)
            && super::btscs::x1_kept(is, c1, mem, j);
        let d = exec_b(is, c1, mem, j)->0;
        super::btrun::lemma_then(is, c, c1, d, mem, 1, j);
        return ((1 + j) as nat, d);
    }
    if !lpass(c1, mem, gset(n)) {
        // At the subject's end (every class but the bail class passes):
        // to the stub, then the bail exit.
        assert(x2 >= c.m.x[1]) by {
            if x2 < c.m.x[1] {
                let cl = mem.cls[mem.subj[x2] as int] as int;
                assert(0 <= mem.subj[x2] < 256);
                assert(0 <= cl < n);
                assert(cl != n - 1);
                assert(gset(n)[cl]);
            }
        }
        let j = choose|j: nat| #[trigger] exec_b(is, c1, mem, j) matches Some(d) && d.m.pc == s && d.m.x[15] == x2 && kc(d, c1)
            && super::btscs::x1_kept(is, c1, mem, j);
        let d = exec_b(is, c1, mem, j)->0;
        super::btrun::lemma_at(is, s - 1, e, 1);
        super::btrun::lemma_s_b(is, d, mem, b3_pc());
        let d2 = exec_b(is, d, mem, 1)->0;
        super::btrun::lemma_then(is, c1, d, d2, mem, j, 1);
        super::btrun::lemma_then(is, c, c1, d2, mem, 1, j + 1);
        return ((1 + j + 1) as nat, d2);
    }
    let j = choose|j: nat| #[trigger] exec_b(is, c1, mem, j) matches Some(d) && d.m.pc == w && d.m.x[15] == x2 + 1 && kc(d, c1)
        && super::btscs::x1_kept(is, c1, mem, j);
    let d = exec_b(is, c1, mem, j)->0;
    super::btrun::lemma_then(is, c, c1, d, mem, 1, j);
    assert(kc(d, c));
    assert(x2 < c.m.x[1]);
    // The wide guard over the `max` units before the position.
    let (jg, d5) = super::btlookn::lemma_wguard_run(is, d, mem, n, max, w, s);
    super::btrun::lemma_then(is, c, d, d5, mem, 1 + j, jg);
    assert(kc(d5, c));
    if d5.m.pc == b3_pc() {
        return ((1 + j + jg) as nat, d5);
    }
    if d5.m.pc == s {
        super::btrun::lemma_at(is, s - 1, e, 1);
        super::btrun::lemma_s_b(is, d5, mem, b3_pc());
        let d6 = exec_b(is, d5, mem, 1)->0;
        super::btrun::lemma_then(is, c, d5, d6, mem, (1 + j + jg) as nat, 1);
        return ((1 + j + jg + 1) as nat, d6);
    }
    assert(d5.m.pc == w + wl);
    assert(x2 >= max);
    assert(forall|i: int| x2 - max <= i < x2 ==> #[trigger] mem.cls[mem.subj[i] as int] as int != n - 1);
    super::btrun::lemma_at(is, s - 1, e, 0);
    assert(d5.m.pc == s - 1);
    super::btrun::lemma_s_b(is, d5, mem, s + 1);
    let d6 = exec_b(is, d5, mem, 1)->0;
    super::btrun::lemma_then(is, c, d5, d6, mem, (1 + j + jg) as nat, 1);
    assert forall|i: int| x2 - max <= i <= x2 implies #[trigger] mem.cls[mem.subj[i] as int] as int != n - 1 by {
        if i == x2 {
            assert(lpass(c1, mem, gset(n)));
            assert(!lbail(c1, mem, n, true));
        }
    }
    ((1 + j + jg + 1) as nat, d6)
}

} // verus!
