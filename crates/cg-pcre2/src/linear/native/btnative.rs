//! JS3' for the backtracking profile, composed (BT1b-ii-b, docs/jit.md
//! section 3.9): [`lemma_bt_native`], a run of the
//! code [`btsim::bt_code`](super::btsim::bt_code) holds, from the entry,
//! that returns answers as the VM spec's state-model run `vm_run_c` at the
//! fuel the call's word gives.
//!
//! - The relation: a machine state at an instruction's head
//!   ([`at_head`]) stands for a `vm_run_c` configuration with its stack of
//!   choice points, and one at the backtrack routine ([`at_back`]) for
//!   `vm_back_c` of the stack. The position is x2, the block's variables
//!   hold the configuration's state ([`btrun::vars_enc`]
//!   (super::btrun::vars_enc)), and the frame region holds the stack frame
//!   by frame ([`stack_enc`]): each frame's site names the instruction
//!   that pushed it, its position and variables are its snapshot's.
//! - The fuel: the calls in w8 and those charged ahead for the rest of the
//!   instruction's block ([`pend`]) are at most the VM's fuel, so a step
//!   the code takes without bailing is one the VM has fuel for.
//! - Each template steps as `vm_run_c` does ([`lemma_head_step`],
//!   [`lemma_back_step`]): to the relation again, a return with the VM's
//!   answer, or the bail exit. The run is the induction over those steps
//!   ([`lemma_run`]).
//! - The search (BT-F): with no frame left the backtrack routine goes to
//!   the next start ([`at_next`], the attempt having answered no match);
//!   its words stand the machine at the first template for the attempt one
//!   on ([`lemma_next_step`]), and [`lemma_search`], the induction over the
//!   attempts, gives [`searched`]: the leftmost start whose attempt
//!   matches.
//! - The read set (#835): with the bail class, each step that does not
//!   bail read its units below 0x80 ([`way_reads`]), so every attempt the
//!   search decides is a run of `btutf::reads_ascii`, which the read-set
//!   theorem (`btutf::lemma_run_view`) carries to the UTF program.
//!
//! The `RepeatOne` templates' steps are [`reps_sim`]'s, which
//! [`btrep::lemma_reps_sim`](super::btrep::lemma_reps_sim) proves of every
//! program the code holds the templates of.

// `Nx` and `Way` are ghost: they exist only in proofs.
#![allow(missing_debug_implementations)]

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::btcheck::{BtEnv, Facts, Shape, cert_bt, entry_bt};
#[cfg(verus_keep_ghost)]
use super::btenc::{B_AT, B_CALLS, B_END, B_HEAP, B_HI, B_UNSET, B_ZERO, V0};
#[cfg(verus_keep_ghost)]
use super::btrun::{
    call_words, data_in, enc_mark, enc_slot, kept29, lemma_at, lemma_back, lemma_bt_stores,
    lemma_charge, lemma_exec_b_one, lemma_exec_b_split, lemma_item, lemma_item_spec, lemma_match,
    lemma_next, lemma_next_at, lemma_nomatch_ret, lemma_push, lemma_s, lemma_s_b, lemma_s_ldr,
    lemma_state, lemma_then, next_blk, next_cost, next_start, push_fr, reach29, reach29_any,
    regs_ok, restore_blk, same_but_vars, sized_b, stores_ok, vars_enc,
};
use super::btsim::Bm;
#[cfg(verus_keep_ghost)]
use super::btsim::{
    BMem, BtLay, b3_pc, back_insns, bail_pc, blast, body_insns, bt_code, charges_ok, chg_insns,
    chg_len, ctl_insns, exec_b, falls, fsb_l, goes_to, head0_pc, in_b, inst_ok, item_ok,
    item_units, lemma_exec_b_mem, match_insns, next_insns, next_pc, nomatch_pc, nsites, nv,
    peek_insns, peeks, pk_insns, prologue_insns, push_insns, push_len, resume_insns, state_insns,
    step_b, straight, tmpl, unit_ok, units_insns, ut_insns, vcode, vstart,
};
#[cfg(verus_keep_ghost)]
use super::btutf::{
    item_reads, lemma_reads_back, lemma_reads_ctl, lemma_reads_item, lemma_reads_state,
    reads_ascii, reads_back,
};
#[cfg(verus_keep_ghost)]
use super::check::{Insn, m64, w32};
#[cfg(verus_keep_ghost)]
use super::sim::{at_code, lemma_at_code_split};
#[cfg(verus_keep_ghost)]
use crate::vm::exec::start_config;
#[cfg(verus_keep_ghost)]
use crate::vm::prog::{Inst, Program, RepeatMode};
use crate::vm::spec::{AttemptView, ChoiceC, Config};
#[cfg(verus_keep_ghost)]
use crate::vm::spec::{
    Ended, Found, VerbKind, lemma_back_cs_at, local_item, local_item_spec, look_g_at, match_ok,
    moved, snap, state_inst, state_step, state_view, verb_kind, vm_back_cs, vm_rep_cs, vm_run_cs,
};

verus! {

broadcast use super::btsim::lemma_bchk_len, super::btsim::lemma_bk, super::btsim::lemma_vs_len;

// ---- The relation ----

/// A frame's words.
pub(crate) open spec fn fw_l(l: BtLay) -> int {
    4 + nv(l)
}

/// Variable `j`'s word for the state `cfg`: a slot as [`enc_slot`] holds
/// it, a register, the match start, or (BT-mark) the mark as [`enc_mark`]
/// holds it.
pub(crate) open spec fn var_word(l: BtLay, cfg: Config, j: int) -> int {
    if j < l.nslots {
        enc_slot(cfg.slots[j])
    } else if j < l.nslots + l.nregs {
        cfg.regs[j - l.nslots]
    } else if j == l.nslots + l.nregs {
        cfg.start
    } else {
        enc_mark(cfg.mark)
    }
}

/// `cfg`'s state fits the variables: the tables' sizes, and every slot,
/// register and the match start below `2^63`, and in a program that sets
/// a mark, the mark too.
pub(crate) open spec fn vars_fit(l: BtLay, cfg: Config) -> bool {
    &&& cfg.slots.len() == l.nslots
    &&& cfg.regs.len() == l.nregs
    &&& forall|j: int| 0 <= j < l.nslots ==> (#[trigger] cfg.slots[j] matches Some(v) ==> 0 <= v < 0x8000_0000_0000_0000)
    &&& forall|r: int| 0 <= r < l.nregs ==> 0 <= #[trigger] cfg.regs[r] < 0x8000_0000_0000_0000
    &&& 0 <= cfg.start < 0x8000_0000_0000_0000
    &&& l.mark ==> 0 <= cfg.mark < 0x8000_0000_0000_0000
}

/// The word `w` holds the aux `aux` of a choice point of the repeat
/// `inst`, as x14 and a frame hold it: a greedy repeat's floor itself; a
/// lazy one's counts left, below `u32::MAX` for a bounded repeat, and
/// `u64::MAX` for an unbounded one, whose counts the spec keeps at
/// `usize::MAX`.
pub(crate) open spec fn rep_word(inst: Inst, aux: int, w: int) -> bool {
    match inst {
        Inst::RepeatOne { max, mode, .. } => if mode == RepeatMode::Lazy {
            if max == u32::MAX {
                aux == usize::MAX as int && w == u64::MAX as int
            } else {
                0 <= aux < u32::MAX as int && w == aux
            }
        } else {
            w == aux
        },
        _ => false,
    }
}

/// The frame at word `b` of `fr` holds the choice point `ch`: its site, of
/// the instruction that pushes it (a `Split` resuming at its second, a
/// `Repeat` at its other way, or the `RepeatOne` itself with its aux word, [`rep_word`]); its snapshot's
/// position and state.
pub(crate) open spec fn frame_enc(fr: Seq<int>, b: int, p: Program<u8>, l: BtLay, ch: ChoiceC) -> bool {
    let s = fr[b];
    let x = snap(ch);
    &&& 0 <= b
    &&& b + fw_l(l) <= fr.len()
    &&& 0 <= s < nsites(l)
    &&& !super::btnapl::closed_fr(l, ch) && !super::btscs::rs_fr(l, ch) ==> fr[b + 1] == x.pos
    &&& 0 <= x.pos
    &&& vars_fit(l, x)
    &&& forall|j: int| 0 <= j < nv(l) ==> #[trigger] fr[b + 4 + j] == var_word(l, x, j)
    &&& match ch {
        // A counted group's test's (BT-count) resumes at its other way
        // (`btsim::count_res`).
        ChoiceC::At(y) => (p.insts@[l.sitek[s]] matches Inst::Split { second, .. } && y.pc == second as int) || (
        p.insts@[l.sitek[s]] is Repeat && y.pc == super::btsim::count_res(p.insts@[l.sitek[s]], l.sitek[s])),
        // BT-vlb: a variable-length lookbehind's retry (`y.pc` below 0).
        ChoiceC::Rep(y, aux) => if y.pc < 0 {
            super::btvlb::retry_enc(fr, b, p, l, y, aux)
        } else {
            p.insts@[l.sitek[s]] is RepeatOne && y.pc == l.sitek[s] && rep_word(p.insts@[l.sitek[s]], aux, fr[b + 2])
        },
        // A group's mark (BT-group): its site is its start's, an atomic
        // group's exactly when the mark is, a lookaround's one the state
        // model runs as a group.
        // BT-napl: a non-atomic lookaround's mark, or a closed marker.
        ChoiceC::Mark(y, kind) => if super::btnapl::closed_fr(l, ch) {
            super::btnapl::closed_enc(fr, b, p, l, y)
        } else if super::btscs::rs_fr(l, ch) {
            // BT-scs: a restore marker.
            super::btscs::rs_enc(fr, b, p, l, y)
        } else {
            y.pc == l.sitek[s] && ((kind is Atomic) == (p.insts@[y.pc] is AtomicStart)) && (kind is Look
                ==> crate::vm::spec::look_gc_at(p, y.pc) || super::btnapl::napl_at(p, l, y.pc) || super::btscs::scs_mark(
                p,
                l,
                y.pc,
            ))
        },
        // A verb's choice point (BT-verbs): its site is the verb's own, a
        // mark-setting one's too (BT-mark part 3, `spec::verb_kind_m`).
        // BT-skipname: or a `(*SKIP:NAME)`'s.
        ChoiceC::Verb(y) => y.pc == l.sitek[s] && (crate::vm::spec::verb_kind_m(p, y.pc) is Some
            || crate::vm::spec::skip_named(p, y.pc) is Some),
        // A call's or a return's mark (BT-recurse): its site is the
        // `Recurse`'s or the `GroupEnd`'s own.
        ChoiceC::Rec(y) => y.pc == l.sitek[s] && (p.insts@[y.pc] is Recurse || p.insts@[y.pc] is GroupEnd),
    }
}

/// The frame region holds the stack `st`, frame `i` at word `i * fw`.
pub(crate) open spec fn stack_enc(fr: Seq<int>, p: Program<u8>, l: BtLay, st: Seq<ChoiceC>) -> bool {
    forall|i: int| 0 <= i < st.len() ==> #[trigger] frame_enc(fr, i * fw_l(l), p, l, st[i])
}

/// What holds of the machine wherever the relation does: the registers
/// the code reads and never writes, the subject (shorter than
/// `usize::MAX`, so an unbounded repeat's run never reaches its count) and
/// the class map, the frame top over the stack `st`, the region's room, and the block's call
/// and data words.
///
/// The view's subject is a prefix of the whole one (BT-view): the memory
/// (`mem.subj`) and x1 are the view's, so a statement that reads them as
/// the end keeps its meaning inside a scanned group's body, whose subject
/// ends at the group's end. [`rel_whole`] adds that the view is the whole
/// subject, where the next start needs it.
///
/// BT-link S2 (`btlink`): in a layout with recursion, the block's link
/// word ([`super::btsim::blink`]) and the frames' words 2 hold the stack's
/// call links ([`super::btlink::link_ok`]). [`rel_nl`] is the rest, which
/// a recursion's mark's pop leaves before its resume stores the link.
pub(crate) open spec fn rel_core(c: Bm, mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>, st: Seq<ChoiceC>) -> bool {
    &&& rel_nl(c, mem, p, l, v, st)
    &&& l.rec ==> super::btlink::link_ok(c.blk[super::btsim::blink(l)], c.fr, mem.frames, p, l, st)
}

/// [`rel_core`] but the call link (BT-link S2).
pub(crate) open spec fn rel_nl(c: Bm, mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>, st: Seq<ChoiceC>) -> bool {
    &&& regs_ok(c.m)
    // BT-link S2: the layout has the link's word exactly when the program
    // has recursion (`btsim::bt_code_u`).
    &&& l.rec == !crate::vm::spec::no_recurse(p)
    &&& mem.subj == v.s
    &&& prefix_of(v.s, v.whole)
    &&& c.m.x[1] == v.s.len()
    &&& v.true_end == v.s.len()
    &&& v.s.len() < 0x8000_0000_0000_0000
    &&& v.s.len() < usize::MAX
    &&& mem.cls == l.cls
    &&& mem.fold == l.fold
    &&& c.m.x[4] == mem.frames
    &&& 0x10000 <= mem.frames
    &&& c.m.x[6] == mem.frames + 8 * (st.len() * fw_l(l))
    &&& c.m.x[6] <= c.m.x[7]
    &&& c.m.x[7] + 0x10000 < m64()
    &&& 8 * c.fr.len() >= c.m.x[7] - mem.frames
    &&& forall|i: int| 0 <= i < c.fr.len() ==> 0 <= #[trigger] c.fr[i] < m64()
    &&& forall|j: int| 0 <= j < c.blk.len() ==> 0 <= #[trigger] c.blk[j] < m64()
    &&& data_in(c.blk, l)
    &&& call_words(c.blk, v)
    &&& 2 <= l.nslots && 0 <= l.nregs && nv(l) <= super::btenc::MAX_VARS
    &&& V0 + nv(l) <= c.blk.len()
    &&& stack_enc(c.fr, p, l, st)
    &&& c.blk[B_AT as int] == mem.at
    &&& c.blk[B_HI as int] == mem.hi
    &&& w32(c.m.x[8]) <= mem.k
    &&& l.mark ==> blast_ok(c.blk, l, mem.last)
    // BT-scs (Q4 (a), (B)): under the flag, the stack's restore markers,
    // and the view's bits.
    &&& super::btscs::rs_inv(l, st, v.whole.len() as int)
    &&& super::btscs::vs_inv(l, v)
}

/// The block's `B_LAST` word ([`blast`]) holds the search's last mark
/// (BT-mark part 3), in a layout with the mark's words. Opaque, as
/// [`prefix_of`]: the step lemmas carry it through [`rel_core`]
/// untouched, and the writers keep it with [`lemma_blast_keep`].
#[verifier::opaque]
pub(crate) open spec fn blast_ok(blk: Seq<int>, l: BtLay, last: int) -> bool {
    &&& 0 <= blast(l) < blk.len()
    &&& blk[blast(l)] == enc_mark(last)
    &&& 0 <= last < 0x8000_0000_0000_0000
}

/// A write that leaves `B_LAST` as it was keeps [`blast_ok`].
pub(crate) proof fn lemma_blast_keep(blk: Seq<int>, blk2: Seq<int>, l: BtLay, last: int)
    requires
        blast_ok(blk, l, last),
        blk2.len() == blk.len(),
        blk2[blast(l)] == blk[blast(l)],
    ensures
        blast_ok(blk2, l, last),
{
    reveal(blast_ok);
}

/// A write of the variables alone ([`same_but_vars`]) keeps
/// [`blast_ok`]: `B_LAST` is past them.
pub(crate) proof fn lemma_blast_vars(blk: Seq<int>, blk2: Seq<int>, l: BtLay, last: int)
    requires
        blast_ok(blk, l, last),
        same_but_vars(blk2, blk, l),
    ensures
        blast_ok(blk2, l, last),
{
    reveal(blast_ok);
    assert(blk2[blast(l)] == blk[blast(l)]);
}

/// A store of the last mark `x` into `B_LAST` (BT-mark part 3, a
/// mark-setting verb's template, `btsim::mark_insns`): the relation
/// holds of the block it leaves over the memory with that last mark
/// ([`mlast`]). `B_LAST` is past the variables and below the data words.
pub(crate) proof fn lemma_blast_set(c: Bm, d: Bm, mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>, st: Seq<ChoiceC>, x: int)
    requires
        rel_core(c, mem, p, l, v, st),
        l.mark,
        0 <= x < 0x8000_0000_0000_0000,
        d.blk == c.blk.update(blast(l), enc_mark(x)),
        d.fr == c.fr,
        d.m.x == c.m.x,
        regs_ok(d.m),
    ensures
        rel_core(d, mlast(mem, x), p, l, v, st),
        forall|j: int| 0 <= j < c.blk.len() && j != blast(l) ==> #[trigger] d.blk[j] == c.blk[j],
{
    reveal(blast_ok);
    let m2 = mlast(mem, x);
    assert(V0 + nv(l) == blast(l) && blast(l) < super::btsim::d0(l));
    assert(0 <= enc_mark(x) < m64());
    assert forall|j: int| 0 <= j < l.data.len() implies #[trigger] d.blk[super::btsim::d0(l) + j] == l.data[j] by {
        assert(c.blk[super::btsim::d0(l) + j] == l.data[j]);
    }
    assert(data_in(d.blk, l));
    assert(call_words(d.blk, v));
    assert(stack_enc(d.fr, p, l, st));
    assert(blast_ok(d.blk, l, x));
}

/// `s` is a prefix of `w`. Opaque (BT-view): the step lemmas carry it
/// through [`rel_core`] untouched, and its subrange left open cost them
/// rlimit; [`lemma_prefix_refl`] and [`lemma_prefix_at`] reveal it.
#[verifier::opaque]
pub(crate) open spec fn prefix_of(s: Seq<u8>, w: Seq<u8>) -> bool {
    s.len() <= w.len() && s == w.subrange(0, s.len() as int)
}

/// Every subject is a prefix of itself: where a view is built from the
/// whole window.
pub(crate) proof fn lemma_prefix_refl(s: Seq<u8>)
    ensures
        prefix_of(s, s),
{
    reveal(prefix_of);
    assert(s == s.subrange(0, s.len() as int));
}

/// A prefix's units are the whole's below its length.
pub(crate) proof fn lemma_prefix_at(s: Seq<u8>, w: Seq<u8>)
    requires
        prefix_of(s, w),
    ensures
        s.len() <= w.len(),
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] == w[i],
{
    reveal(prefix_of);
    assert forall|i: int| 0 <= i < s.len() implies #[trigger] s[i] == w[i] by {
        assert(s[i] == w.subrange(0, s.len() as int)[i]);
    }
}

/// An anchor outside UTF mode answers over a prefix view as over the
/// view cut to its own subject: it reads the whole subject only before
/// the position (`was_newline_spec`), within the prefix.
pub(crate) proof fn lemma_anchor_prefix(
    a: crate::vm::prog::Anchor,
    s: Seq<u8>,
    whole: Seq<u8>,
    true_end: int,
    notbol: bool,
    noteol: bool,
    start_offset: int,
    nl: crate::vm::prog::Newline,
    pos: int,
)
    requires
        prefix_of(s, whole),
        0 <= pos <= s.len(),
    ensures
        crate::vm::spec::anchor_spec(a, s, whole, true_end, notbol, noteol, start_offset, nl, false, pos)
            == crate::vm::spec::anchor_spec(a, s, s, true_end, notbol, noteol, start_offset, nl, false, pos),
{
    lemma_prefix_at(s, whole);
    if 1 <= pos {
        assert(whole[pos - 1] == s[pos - 1]);
        if pos >= 2 {
            assert(whole[pos - 2] == s[pos - 2]);
        }
        assert(<u8 as crate::vm::exec::CodeUnit>::spec_unicode_newline_before(whole, pos, false)
            == <u8 as crate::vm::exec::CodeUnit>::spec_unicode_newline_before(s, pos, false));
    }
    assert(crate::vm::spec::was_newline_spec(whole, pos, nl, false) == crate::vm::spec::was_newline_spec(s, pos, nl, false))
        by {
        reveal(crate::vm::spec::was_newline_spec);
    }
}

/// [`rel_core`] for a view of the subject (BT-send). Since BT-view
/// [`rel_core`] itself is over any prefix view, so this is its other name.
pub(crate) open spec fn rel_view(c: Bm, mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>, st: Seq<ChoiceC>) -> bool {
    rel_core(c, mem, p, l, v, st)
}

/// [`rel_core`] with the view's subject the whole one (BT-view): what the
/// next start ([`at_next`]) needs, x1 the whole subject's length.
pub(crate) open spec fn rel_whole(c: Bm, mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>, st: Seq<ChoiceC>) -> bool {
    &&& rel_core(c, mem, p, l, v, st)
    &&& v.whole == v.s
}

/// [`rel_whole`] is [`rel_core`] at the whole view, and [`rel_view`] is
/// [`rel_core`].
pub(crate) proof fn lemma_rel_core_view(c: Bm, mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>, st: Seq<ChoiceC>)
    ensures
        rel_whole(c, mem, p, l, v, st) == (rel_core(c, mem, p, l, v, st) && v.whole == v.s),
        rel_view(c, mem, p, l, v, st) == rel_core(c, mem, p, l, v, st),
{
}

/// The calls charged ahead for instruction `k` at its head: none at a
/// block's head, which charges them, else the rest of its block's.
pub(crate) open spec fn pend(l: BtLay, k: int) -> int {
    if l.chg[k] > 0 {
        0
    } else {
        l.pre[k]
    }
}

/// `c` at the head of instruction `cfg.pc` stands for `vm_run_c` from
/// `cfg` with the stack `st` and fuel `f`.
pub(crate) open spec fn at_head(
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
) -> bool {
    &&& rel_core(c, mem, p, l, v, st)
    &&& 0 <= cfg.pc < p.insts@.len()
    &&& c.m.pc == l.heads[cfg.pc]
    &&& c.m.x[2] == cfg.pos
    &&& 0 <= cfg.pos <= v.s.len()
    &&& vars_enc(c.blk, l, cfg)
    &&& w32(c.m.x[8]) + pend(l, cfg.pc) <= f
}

/// [`at_head`] past the head's charge: the calls for the rest of the
/// block are paid.
pub(crate) open spec fn at_body(
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
) -> bool {
    &&& rel_core(c, mem, p, l, v, st)
    &&& 0 <= cfg.pc < p.insts@.len()
    &&& c.m.pc == l.heads[cfg.pc] + chg_len(l.chg[cfg.pc])
    &&& c.m.x[2] == cfg.pos
    &&& 0 <= cfg.pos <= v.s.len()
    &&& vars_enc(c.blk, l, cfg)
    &&& w32(c.m.x[8]) + l.pre[cfg.pc] <= f
}

/// `c` at the backtrack routine stands for `vm_back_c` of the stack `st`
/// with fuel `f`.
pub(crate) open spec fn at_back(c: Bm, mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>, st: Seq<ChoiceC>, f: nat) -> bool {
    &&& rel_core(c, mem, p, l, v, st)
    &&& c.m.pc == l.back
    &&& w32(c.m.x[8]) <= f
}

/// `c` at the resume template of the `RepeatOne` at `x.pc`, the backtrack
/// routine having popped its frame `Rep(x, aux)` off the stack `st`: the
/// snapshot's position and state restored, the aux word in x14
/// ([`rep_word`]).
pub(crate) open spec fn at_resume_rep(
    c: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    st: Seq<ChoiceC>,
    x: Config,
    aux: int,
    f: nat,
) -> bool {
    &&& rel_core(c, mem, p, l, v, st)
    &&& 0 <= x.pc < p.insts@.len()
    &&& p.insts@[x.pc] is RepeatOne
    &&& 0 <= l.site[x.pc] < nsites(l)
    &&& c.m.pc == l.res[l.site[x.pc]]
    &&& c.m.x[2] == x.pos
    &&& 0 <= x.pos <= v.s.len()
    &&& vars_enc(c.blk, l, x)
    &&& rep_word(p.insts@[x.pc], aux, c.m.x[14])
    &&& w32(c.m.x[8]) <= f
}

// ---- Answers and steps ----

/// A slot word read back: `u64::MAX` is unset.
pub(crate) open spec fn dec_slot(w: int) -> Option<int> {
    if w == u64::MAX as int {
        None
    } else {
        Some(w)
    }
}

/// The match the block reports: the start from the variables, the end
/// from the result word, and the slots.
pub(crate) open spec fn found_of(blk: Seq<int>, l: BtLay) -> Found {
    (blk[vstart(l)], blk[B_END as int], Seq::new(l.nslots as nat, |j: int| dec_slot(blk[V0 + j])))
}

/// What a return reports: status 1 a match ([`found_of`]), 0 none.
pub(crate) open spec fn answer(d: Bm, l: BtLay) -> Option<Ended> {
    if d.m.x[0] == 1 {
        Some(Ended::Match(found_of(d.blk, l)))
    } else if d.m.x[0] == 0 {
        Some(Ended::NoMatch)
    } else {
        None
    }
}

/// The outcome a verb's end leaves in the block (BT-verbs,
/// `btsim::vend_insns`): its code in `B_AT` (`btsim::vcode`), and a
/// `(*SKIP)`'s position in `B_END`; `None` for any other word, a start
/// among them.
pub(crate) open spec fn vanswer(blk: Seq<int>) -> Option<Ended> {
    let w = blk[B_AT as int];
    if w == vcode(Some(VerbKind::Commit)) {
        Some(Ended::Commit)
    } else if w == vcode(Some(VerbKind::Prune)) || w == vcode(Some(VerbKind::Then)) {
        Some(Ended::Prune)
    } else if w == vcode(Some(VerbKind::Skip)) {
        Some(Ended::Skip(blk[B_END as int]))
    } else {
        None
    }
}

/// `d` is at a return.
pub(crate) open spec fn fin(is: Seq<Insn>, d: Bm) -> bool {
    0 <= d.m.pc < is.len() && is[d.m.pc] is Ret
}

/// Where a step of the relation lands: a head or the backtrack routine
/// standing for a VM term, a return, or the bail exit.
#[allow(dead_code)]
pub(crate) ghost enum Nx {
    Head(Config, Seq<ChoiceC>, nat),
    Back(Seq<ChoiceC>, nat),
    Ret,
    Bail,
    B3,
    Next,
    Verb,
    /// A head at another view `w` of the subject, over its memory
    /// ([`vmem`]) (BT-view): a template that narrows or restores the view.
    HeadV(AttemptView<u8>, Config, Seq<ChoiceC>, nat),
    /// The backtrack routine at another view `w`, over its memory
    /// (BT-view).
    BackV(AttemptView<u8>, Seq<ChoiceC>, nat),
    /// A head over the memory with another last mark `x` ([`mlast`])
    /// (BT-mark part 3): a mark-setting verb's template, past the store of
    /// `B_LAST`. Nothing lands here until a layout has the mark's words.
    HeadM(int, Config, Seq<ChoiceC>, nat),
}

/// The memory `mem` with the search's last mark `x` (BT-mark part 3).
pub(crate) open spec fn mlast(mem: BMem, x: int) -> BMem {
    BMem { last: x, ..mem }
}

/// The skip reads no last mark: [`mlast`] leaves where it takes a start.
pub(crate) proof fn lemma_skip_to_last(mem: BMem, x: int, skip: Seq<bool>, a: int, end: int)
    ensures
        super::btskip::skip_to(mlast(mem, x), skip, a, end) == super::btskip::skip_to(mem, skip, a, end),
    decreases end - a,
{
    if a < end {
        lemma_skip_to_last(mem, x, skip, a + 1, end);
    }
}

/// `e` is at the next start (BT-F, `btsim::next_insns`) with no frame
/// left: the attempt from `mem.at` failed.
pub(crate) open spec fn at_next(e: Bm, mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>) -> bool {
    &&& rel_whole(e, mem, p, l, v, Seq::<ChoiceC>::empty())
    &&& e.m.pc == next_pc(l)
}

// ---- The VM terms the relation stands for (BT-mark part 3) ----
//
// The relation's statements name the VM term through these: the run with
// marks, `spec_csm::vm_run_csm`, whose answer carries the marks and
// whose `last` is the search's (`mem.last`). A return and a verb's end
// compare the answer without its marks ([`ret_ok`], [`verb_t`]) until a
// layout has the mark's words; [`lemma_search`] takes the run without
// marks from it (`spec_csm::lemma_run_csm_cs`, no mark-setting verb in
// `bt_code`'s program).

/// The VM term a step of the relation stands for.
#[cfg(verus_keep_ghost)]
pub(crate) type BtT = Option<(Ended, crate::vm::spec::MarkPair)>;

/// The run from `cfg` over the stack `st` with fuel `f`, at the view `v`
/// over the memory `mem`.
pub(crate) open spec fn run_t(
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    mem: BMem,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
) -> BtT {
    crate::vm::spec_csm::vm_run_csm(p, l.ctx, v, mem.last, cfg, st, f)
}

/// Backtracking the stack `st` with fuel `f`, at the view `v` over the
/// memory `mem`.
pub(crate) open spec fn back_t(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, st: Seq<ChoiceC>, f: nat) -> BtT {
    crate::vm::spec_csm::vm_back_csm(p, l.ctx, v, mem.last, st, f)
}

/// The attempt's no-match answer, over the memory `mem`.
pub(crate) open spec fn nomatch_t(mem: BMem) -> BtT {
    Some((Ended::NoMatch, crate::vm::spec::MarkPair { mark: 0, last: mem.last }))
}

/// The match `cfg` ends at its position, over the memory `mem`.
pub(crate) open spec fn found_t(mem: BMem, cfg: Config) -> BtT {
    Some(crate::vm::spec::marked(Ended::Match((cfg.start, cfg.pos, cfg.slots)), cfg, mem.last))
}

/// The run's answer `e`, ended from `cfg` (an `(*ACCEPT)`'s,
/// `spec::accept_end`), over the memory `mem`.
pub(crate) open spec fn end_t(mem: BMem, cfg: Config, e: Ended) -> BtT {
    Some(crate::vm::spec::marked(e, cfg, mem.last))
}

/// A `RepeatOne`'s next count `r` from `c` (`spec::vm_rep_cs`).
pub(crate) open spec fn rep_t(
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    mem: BMem,
    c: Config,
    r: crate::vm::spec::RepNext,
    st: Seq<ChoiceC>,
    f: nat,
) -> BtT {
    crate::vm::spec_csm::vm_rep_csm(p, l.ctx, v, mem.last, c, r, st, f)
}

/// A return's answer ([`answer`]) is the term `t`'s, and (BT-mark part
/// 3) in a layout with the mark's words so are its marks
/// ([`ret_marks`]).
pub(crate) open spec fn ret_ok(e: Bm, l: BtLay, mem: BMem, t: BtT) -> bool {
    &&& answer(e, l) == crate::vm::spec::ended_of(t)
    &&& l.mark ==> ret_marks(e, l, t)
}

/// A verb's end's outcome ([`vanswer`]) is an outcome and the term `t`'s,
/// and (BT-mark part 3) in a layout with the mark's words so are its
/// marks ([`verb_marks`]).
pub(crate) open spec fn verb_t(e: Bm, l: BtLay, mem: BMem, t: BtT) -> bool {
    &&& vanswer(e.blk) is Some && vanswer(e.blk) == crate::vm::spec::ended_of(t)
    &&& l.mark ==> verb_marks(e, l, t)
}

/// A return `d` with status 1 answering as the term `t`, the attempt's
/// start `at` still in `B_AT`, and (BT-mark part 3) in a layout with the
/// mark's words with `t`'s marks ([`ret_marks`]): what [`lemma_run`]
/// says of a match.
pub(crate) open spec fn ran_ret(d: Bm, l: BtLay, t: BtT, at: int) -> bool {
    &&& d.m.x[0] == 1
    &&& answer(d, l) == crate::vm::spec::ended_of(t)
    &&& d.blk[B_AT as int] == at
    &&& l.mark ==> ret_marks(d, l, t)
}

/// A return `d` with status 0 and a verb's outcome, the term `t`'s, and
/// (BT-mark part 3) in a layout with the mark's words with `t`'s marks
/// ([`verb_marks`]): what [`lemma_run`] says of a verb's end.
pub(crate) open spec fn ran_verb(d: Bm, l: BtLay, t: BtT) -> bool {
    &&& d.m.x[0] == 0
    &&& vanswer(d.blk) is Some
    &&& vanswer(d.blk) == crate::vm::spec::ended_of(t)
    &&& l.mark ==> verb_marks(d, l, t)
}

/// The mark a block word holds (BT-mark part 3): [`enc_mark`]'s inverse,
/// `u64::MAX` (`B_UNSET`'s value) for none.
pub(crate) open spec fn dec_mark(w: int) -> int {
    if w == u64::MAX as int {
        0
    } else {
        w + 1
    }
}

/// [`dec_mark`] undoes [`enc_mark`] for a mark below `2^63`.
pub(crate) proof fn lemma_dec_mark(m: int)
    requires
        0 <= m < 0x8000_0000_0000_0000,
    ensures
        dec_mark(enc_mark(m)) == m,
{
}

/// A match's marks in the block (BT-mark part 3): the mark variable's
/// mark and `B_LAST`'s. Opaque, so that the proofs that unfold
/// [`lands`] do not carry it.
#[verifier::opaque]
pub(crate) open spec fn ret_marks(e: Bm, l: BtLay, t: BtT) -> bool {
    t matches Some((_, mp)) && mp.mark == dec_mark(e.blk[super::btsim::vmark(l)]) && mp.last == dec_mark(
        e.blk[blast(l)],
    )
}

/// A verb's end's marks in the block (BT-mark part 3): no mark, as
/// `spec::marked` gives an answer that is no match, and `B_LAST`'s.
/// Opaque, as [`ret_marks`] is.
#[verifier::opaque]
pub(crate) open spec fn verb_marks(e: Bm, l: BtLay, t: BtT) -> bool {
    t matches Some((_, mp)) && mp.mark == 0 && mp.last == dec_mark(e.blk[blast(l)])
}

/// `e` is where `nx` says, standing for the VM term `t`; a return's status
/// is 0 or 1 and its answer `t`.
pub(crate) open spec fn lands(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    e: Bm,
    nx: Nx,
    t: BtT,
) -> bool {
    match nx {
        Nx::Head(cfg, st, f) => at_head(e, mem, p, l, v, cfg, st, f) && t == run_t(p, l, v, mem, cfg, st, f),
        Nx::Back(st, f) => at_back(e, mem, p, l, v, st, f) && t == back_t(p, l, v, mem, st, f),
        Nx::Ret => fin(is, e) && e.m.x[0] == 1 && ret_ok(e, l, mem, t) && e.blk[B_AT as int] == mem.at,
        Nx::Bail => e.m.pc == bail_pc() && regs_ok(e.m),
        Nx::B3 => e.m.pc == b3_pc() && regs_ok(e.m) && e.blk[B_AT as int] == mem.at,
        Nx::Next => at_next(e, mem, p, l, v) && t == nomatch_t(mem),
        Nx::Verb => e.m.pc == nomatch_pc() && regs_ok(e.m) && verb_t(e, l, mem, t),
        // BT-view: only a layout that narrows the view lands at another
        // one ([`lands_view`]).
        Nx::HeadV(..) => l.scs && lands_view(mem, p, l, v, e, nx, t),
        Nx::BackV(..) => l.scs && lands_view(mem, p, l, v, e, nx, t),
        // BT-mark part 3: only a layout with the mark's words lands with
        // another last mark ([`lands_m`]).
        Nx::HeadM(..) => l.mark && lands_m(mem, p, l, v, e, nx, t),
    }
}

/// [`lands`]' arm with another last mark `x` (BT-mark part 3), over the
/// memory [`mlast`] gives, for a layout with no bail class that keeps the
/// view. Opaque, as [`lands_view`] is; [`lemma_run`] reveals it.
#[verifier::opaque]
pub(crate) open spec fn lands_m(mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>, e: Bm, nx: Nx, t: BtT) -> bool {
    match nx {
        Nx::HeadM(x, cfg, st, f) => !l.scs && at_head(e, mlast(mem, x), p, l, v, cfg, st, f) && t == run_t(
            p,
            l,
            v,
            mlast(mem, x),
            cfg,
            st,
            f,
        ),
        _ => false,
    }
}

/// [`lands`]' arms at another view `w` over its memory `mw` (BT-view),
/// with the bail class too (BT-scs-u part b). Opaque, so that the step lemmas, which
/// unfold [`lands`], do not carry them; [`lemma_run`] reveals it.
#[verifier::opaque]
pub(crate) open spec fn lands_view(mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>, e: Bm, nx: Nx, t: BtT) -> bool {
    match nx {
        Nx::HeadV(w, cfg, st, f) => w.whole == v.whole && at_head(e, vmem(mem, w), p, l, w, cfg, st, f) && t
            == run_t(p, l, w, vmem(mem, w), cfg, st, f),
        Nx::BackV(w, st, f) => w.whole == v.whole && at_back(e, vmem(mem, w), p, l, w, st, f) && t == back_t(
            p,
            l,
            w,
            vmem(mem, w),
            st,
            f,
        ),
        _ => false,
    }
}

/// A step of the relation: `j` machine steps to `e`, landing as `nx`.
#[allow(dead_code)]
pub(crate) ghost struct Way {
    pub j: nat,
    pub e: Bm,
    pub nx: Nx,
}

/// The step `w` from `c` takes at least one machine step and lands
/// standing for `t`.
pub(crate) open spec fn way_ok(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    w: Way,
    t: BtT,
) -> bool {
    &&& w.j >= 1
    &&& exec_b(is, c, mem, w.j) == Some(w.e)
    &&& lands(is, mem, p, l, v, w.e, w.nx, t)
}

/// The reads of the VM term `nx` stands for are below 0x80
/// ([`btutf::reads_ascii`](super::btutf::reads_ascii)): the run from a
/// head, or backtracking. Anywhere else nothing is left to read.
pub(crate) open spec fn nx_reads(p: Program<u8>, v: AttemptView<u8>, nx: Nx) -> bool {
    match nx {
        Nx::Head(cfg, st, f) => reads_ascii(p, v, cfg, st, f),
        Nx::Back(st, f) => reads_back(p, v, st, f),
        // BT-scs-u: at another view, the reads over it.
        Nx::HeadV(w, cfg, st, f) => reads_ascii(p, w, cfg, st, f),
        Nx::BackV(w, st, f) => reads_back(p, w, st, f),
        // BT-verbs-mu: past a mark-setting verb, with another last mark.
        Nx::HeadM(_, cfg, st, f) => reads_ascii(p, v, cfg, st, f),
        _ => true,
    }
}

/// The step `w` keeps the read set: unless it bails, the reads of the
/// term it lands at give `r`, the reads of the term it came from. With
/// the bail class, a template that does not bail read every unit it read
/// below 0x80.
pub(crate) open spec fn way_reads(p: Program<u8>, v: AttemptView<u8>, w: Way, r: bool) -> bool {
    !(w.nx is Bail || w.nx is B3) ==> (nx_reads(p, v, w.nx) ==> r)
}

/// From `c` the code takes a step of the relation standing for `t`, and,
/// with the bail class, keeping the read set `r`.
pub(crate) open spec fn leads(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    t: BtT,
    r: bool,
) -> bool {
    exists|w: Way| #[trigger] way_ok(is, mem, p, l, v, c, w, t) && (l.bail ==> way_reads(p, v, w, r))
}

/// The `RepeatOne` templates step as the VM spec does. From a repeat's
/// head, its forward template (`btsim::rep_insns`, against `rep_start` and
/// `vm_rep_c`) takes a step of the relation standing for `vm_run_c` there;
/// from its resume template after the backtrack routine popped its frame
/// (`btsim::resume_insns`, against `rep_back`), one standing for
/// `vm_back_c` of the stack with the frame on it
/// ([`btrep::lemma_reps_sim`](super::btrep::lemma_reps_sim)), keeping the
/// read set ([`way_reads`]).
pub(crate) open spec fn reps_sim(is: Seq<Insn>, mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>) -> bool {
    &&& forall|c: Bm, cfg: Config, st: Seq<ChoiceC>, f: nat|
        #[trigger] at_head(c, mem, p, l, v, cfg, st, f) && p.insts@[cfg.pc] is RepeatOne ==> leads(
            is,
            mem,
            p,
            l,
            v,
            c,
            run_t(p, l, v, mem, cfg, st, f),
            reads_ascii(p, v, cfg, st, f),
        )
    &&& forall|c: Bm, st: Seq<ChoiceC>, x: Config, aux: int, f: nat|
        #[trigger] at_resume_rep(c, mem, p, l, v, st, x, aux, f) ==> leads(
            is,
            mem,
            p,
            l,
            v,
            c,
            back_t(p, l, v, mem, st.push(ChoiceC::Rep(x, aux)), f),
            reads_back(p, v, st.push(ChoiceC::Rep(x, aux)), f),
        )
}

/// The memory of the view `w` (BT-view): the window memory `mem` with its
/// subject cut to the view's.
pub(crate) open spec fn vmem(mem: BMem, w: AttemptView<u8>) -> BMem {
    BMem { subj: w.s, ..mem }
}

/// [`reps_sim`] at every view's memory (BT-view) and every last mark
/// (BT-mark part 3): the `RepeatOne` templates' steps over whichever view
/// the run is in, whichever mark it last set.
pub(crate) open spec fn reps_all(is: Seq<Insn>, wm: BMem, p: Program<u8>, l: BtLay) -> bool {
    forall|w: AttemptView<u8>, x: int| #[trigger] reps_sim(is, mlast(vmem(wm, w), x), p, l, w)
}

/// What [`lemma_run`] cannot prove of a layout that narrows the view
/// (BT-view; `l.scs`, which no layout has until BT-scs proves this of its
/// own), over the window memory `wm` of the attempt at the view `v0`
/// whose run starts at `c0`. Each clause is over the states that run
/// reaches (`exec_b(is, c0, wm, i)`), so BT-scs can discharge it from an
/// invariant of its code's runs:
///
/// - (head) at a narrowed view a head takes a step, over the view's
///   memory, landing as `vm_run_cs` says, that is also the run over the
///   window: BT-scs takes [`lemma_head_step`]'s way and shows that it
///   reads the subject within the view until that template's landing
///   ([`loads_in`](super::btrun::loads_in),
///   [`lemma_way_loads`](super::btrun::lemma_way_loads)); a restoring
///   template puts back a longer end in x1 and branches to its landing
///   with no load;
/// - (back) the same for the backtrack routine at a narrowed view, as
///   `vm_back_cs` says (an empty stack there is BT-scs's to rule out:
///   a narrowed view's restore frame is below it);
/// - (next) a state at the next start at a whole view is at it at `v0`:
///   the views agree on what [`rel_whole`] reads (the subject, the true
///   end and the call's words), whatever `start`, `in_scs` and `end`
///   they hold.
///
/// BT-scs: the (head) and (back) clauses hold at every view of such a
/// layout, the whole one too, past the empty templates [`lemma_run`]
/// steps over itself; at a whole view the way is [`lemma_head_step`]'s
/// or [`lemma_back_step`]'s, over the window itself. The restore
/// markers' bits (Q4) are [`rel_core`]'s, so each landing keeps them.
///
/// Opaque: [`lemma_run`] takes each clause through its own lemma
/// ([`lemma_scs_head`], [`lemma_scs_back`], [`lemma_scs_next`]).
#[verifier::opaque]
pub(crate) open spec fn scs_sim(is: Seq<Insn>, wm: BMem, c0: Bm, v0: AttemptView<u8>, p: Program<u8>, l: BtLay) -> bool {
    &&& forall|i: nat, c: Bm, v: AttemptView<u8>, cfg: Config, st: Seq<ChoiceC>, f: nat|
        #![trigger exec_b(is, c0, wm, i), at_head(c, vmem(wm, v), p, l, v, cfg, st, f)]
        exec_b(is, c0, wm, i) == Some(c) && at_head(c, vmem(wm, v), p, l, v, cfg, st, f) && v.whole == wm.subj && !(
        p.insts@[cfg.pc] matches Inst::Jump(tt) && tt == cfg.pc + 1 && l.chg[cfg.pc] == 0) && !(p.insts@[cfg.pc] is Callout
            && l.chg[cfg.pc] == 0) ==> exists|w: Way|
            #[trigger] way_ok(is, vmem(wm, v), p, l, v, c, w, run_t(p, l, v, vmem(wm, v), cfg, st, f)) && exec_b(is, c, wm, w.j)
                == Some(w.e) && (l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)))
    &&& forall|i: nat, c: Bm, v: AttemptView<u8>, st: Seq<ChoiceC>, f: nat|
        #![trigger exec_b(is, c0, wm, i), at_back(c, vmem(wm, v), p, l, v, st, f)]
        exec_b(is, c0, wm, i) == Some(c) && at_back(c, vmem(wm, v), p, l, v, st, f) && v.whole == wm.subj ==> exists|w: Way|
            #[trigger] way_ok(is, vmem(wm, v), p, l, v, c, w, back_t(p, l, v, vmem(wm, v), st, f)) && exec_b(is, c, wm, w.j)
                == Some(w.e) && (l.bail ==> way_reads(p, v, w, reads_back(p, v, st, f)))
    &&& forall|i: nat, e: Bm, v: AttemptView<u8>|
        #![trigger exec_b(is, c0, wm, i), at_next(e, vmem(wm, v), p, l, v)]
        exec_b(is, c0, wm, i) == Some(e) && at_next(e, vmem(wm, v), p, l, v) && v.whole == wm.subj ==> at_next(
            e,
            wm,
            p,
            l,
            v0,
        )
}

/// [`scs_sim`]'s head clause: a reached head steps as `vm_run_cs` says,
/// over the view's memory and over the window alike.
proof fn lemma_scs_head(
    is: Seq<Insn>,
    wm: BMem,
    c0: Bm,
    v0: AttemptView<u8>,
    p: Program<u8>,
    l: BtLay,
    i: nat,
    c: Bm,
    v: AttemptView<u8>,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
) -> (w: Way)
    requires
        scs_sim(is, wm, c0, v0, p, l),
        exec_b(is, c0, wm, i) == Some(c),
        at_head(c, vmem(wm, v), p, l, v, cfg, st, f),
        v.whole == wm.subj,
        !(p.insts@[cfg.pc] matches Inst::Jump(tt) && tt == cfg.pc + 1 && l.chg[cfg.pc] == 0),
        !(p.insts@[cfg.pc] is Callout && l.chg[cfg.pc] == 0),
    ensures
        way_ok(is, vmem(wm, v), p, l, v, c, w, run_t(p, l, v, vmem(wm, v), cfg, st, f)),
        exec_b(is, c, wm, w.j) == Some(w.e),
        l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
{
    reveal(scs_sim);
    choose|w: Way|
        #[trigger] way_ok(is, vmem(wm, v), p, l, v, c, w, run_t(p, l, v, vmem(wm, v), cfg, st, f)) && exec_b(is, c, wm, w.j)
            == Some(w.e) && (l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)))
}

/// [`scs_sim`]'s back clause: the backtrack routine reached steps as
/// `vm_back_cs` says, over the view's memory and over the window alike.
proof fn lemma_scs_back(
    is: Seq<Insn>,
    wm: BMem,
    c0: Bm,
    v0: AttemptView<u8>,
    p: Program<u8>,
    l: BtLay,
    i: nat,
    c: Bm,
    v: AttemptView<u8>,
    st: Seq<ChoiceC>,
    f: nat,
) -> (w: Way)
    requires
        scs_sim(is, wm, c0, v0, p, l),
        exec_b(is, c0, wm, i) == Some(c),
        at_back(c, vmem(wm, v), p, l, v, st, f),
        v.whole == wm.subj,
    ensures
        way_ok(is, vmem(wm, v), p, l, v, c, w, back_t(p, l, v, vmem(wm, v), st, f)),
        exec_b(is, c, wm, w.j) == Some(w.e),
        l.bail ==> way_reads(p, v, w, reads_back(p, v, st, f)),
{
    reveal(scs_sim);
    choose|w: Way|
        #[trigger] way_ok(is, vmem(wm, v), p, l, v, c, w, back_t(p, l, v, vmem(wm, v), st, f)) && exec_b(is, c, wm, w.j)
            == Some(w.e) && (l.bail ==> way_reads(p, v, w, reads_back(p, v, st, f)))
}

/// [`scs_sim`]'s next clause: a reached state at the next start at a
/// whole view is at it at `v0`.
proof fn lemma_scs_next(
    is: Seq<Insn>,
    wm: BMem,
    c0: Bm,
    v0: AttemptView<u8>,
    p: Program<u8>,
    l: BtLay,
    i: nat,
    e: Bm,
    v: AttemptView<u8>,
)
    requires
        scs_sim(is, wm, c0, v0, p, l),
        exec_b(is, c0, wm, i) == Some(e),
        at_next(e, vmem(wm, v), p, l, v),
        v.whole == wm.subj,
    ensures
        at_next(e, wm, p, l, v0),
{
    reveal(scs_sim);
}

// ---- Runs ----

/// A run that reached a return `d` in `k` steps passed every state it was
/// in `j` steps on, `j <= k`, and reaches `d` from there.
pub(crate) proof fn lemma_det(is: Seq<Insn>, c: Bm, mem: BMem, j: nat, e: Bm, k: nat, d: Bm)
    requires
        exec_b(is, c, mem, j) == Some(e),
        exec_b(is, c, mem, k) == Some(d),
        fin(is, d),
    ensures
        j <= k,
        exec_b(is, e, mem, (k - j) as nat) == Some(d),
{
    if j > k {
        lemma_exec_b_split(is, c, mem, k, (j - k) as nat);
        assert(k + (j - k) as nat == j);
        lemma_exec_b_split(is, d, mem, 1, (j - k - 1) as nat);
        lemma_exec_b_one(is, d, mem);
        reveal(step_b);
        assert(exec_b(is, d, mem, 1) is None);
        assert(1 + (j - k - 1) as nat == (j - k) as nat);
    } else {
        lemma_exec_b_split(is, c, mem, j, (k - j) as nat);
        assert(j + (k - j) as nat == k);
    }
}

/// A return takes no step.
proof fn lemma_fin_stops(is: Seq<Insn>, d: Bm, mem: BMem, k: nat)
    requires
        fin(is, d),
        k >= 1,
    ensures
        exec_b(is, d, mem, k) is None,
{
    lemma_exec_b_split(is, d, mem, 1, (k - 1) as nat);
    lemma_exec_b_one(is, d, mem);
    reveal(step_b);
    assert(1 + (k - 1) as nat == k);
}

/// A step `w` from `d`, `j` steps after `c`, is one from `c`.
pub(crate) proof fn lemma_way_after(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    d: Bm,
    j: nat,
    w: Way,
    t: BtT,
) -> (r: Way)
    requires
        exec_b(is, c, mem, j) == Some(d),
        way_ok(is, mem, p, l, v, d, w, t),
    ensures
        way_ok(is, mem, p, l, v, c, r, t),
        r.nx == w.nx,
        // BT-scs: the run's length, for `btscs::x1_kept` (main's (A)).
        r.j == j + w.j,
{
    lemma_then(is, c, d, w.e, mem, j, w.j);
    Way { j: j + w.j, ..w }
}

// ---- Arithmetic of the frames ----

/// The frame words of `n` frames.
pub(crate) proof fn lemma_fw(l: BtLay, n: int)
    requires
        0 <= n,
        1 <= nv(l),
    ensures
        n * fw_l(l) >= 0,
        (n + 1) * fw_l(l) == n * fw_l(l) + fw_l(l),
        n == 0 ==> n * fw_l(l) == 0,
        n >= 1 ==> (n - 1) * fw_l(l) == n * fw_l(l) - fw_l(l),
        n >= 1 ==> n * fw_l(l) >= fw_l(l),
        forall|i: int| 0 <= i < n ==> #[trigger] (i * fw_l(l)) + fw_l(l) <= n * fw_l(l),
{
    let w = fw_l(l);
    assert(n * w >= 0) by (nonlinear_arith)
        requires
            0 <= n,
            w > 0,
    ;
    assert((n + 1) * w == n * w + w) by (nonlinear_arith);
    if n >= 1 {
        assert((n - 1) * w == n * w - w) by (nonlinear_arith);
        assert(n * w >= w) by (nonlinear_arith)
            requires
                n >= 1,
                w > 0,
        ;
    }
    assert forall|i: int| 0 <= i < n implies #[trigger] (i * w) + w <= n * w by {
        assert((i + 1) * w <= n * w) by (nonlinear_arith)
            requires
                i + 1 <= n,
                w > 0,
        ;
        assert((i + 1) * w == i * w + w) by (nonlinear_arith);
    }
}

/// [`frame_enc`] reads only the frame's words.
proof fn lemma_frame_keep(fr: Seq<int>, fr2: Seq<int>, b: int, p: Program<u8>, l: BtLay, ch: ChoiceC)
    requires
        frame_enc(fr, b, p, l, ch),
        fr2.len() == fr.len(),
        forall|i: int| b <= i < b + fw_l(l) ==> #[trigger] fr2[i] == fr[i],
    ensures
        frame_enc(fr2, b, p, l, ch),
{
    assert(fr2[b] == fr[b] && fr2[b + 1] == fr[b + 1] && fr2[b + 2] == fr[b + 2]);
    assert forall|j: int| 0 <= j < nv(l) implies #[trigger] fr2[b + 4 + j] == var_word(l, snap(ch), j) by {
        assert(fr2[b + 4 + j] == fr[b + 4 + j]);
    }
}

/// The stack with a frame pushed above it.
pub(crate) proof fn lemma_stack_push(fr: Seq<int>, fr2: Seq<int>, p: Program<u8>, l: BtLay, st: Seq<ChoiceC>, ch: ChoiceC)
    requires
        stack_enc(fr, p, l, st),
        1 <= nv(l),
        fr2.len() == fr.len(),
        forall|i: int| 0 <= i < st.len() * fw_l(l) ==> #[trigger] fr2[i] == fr[i],
        frame_enc(fr2, st.len() * fw_l(l), p, l, ch),
    ensures
        stack_enc(fr2, p, l, st.push(ch)),
{
    let s2 = st.push(ch);
    lemma_fw(l, st.len() as int);
    assert forall|i: int| 0 <= i < s2.len() implies #[trigger] frame_enc(fr2, i * fw_l(l), p, l, s2[i]) by {
        if i < st.len() {
            assert(s2[i] == st[i]);
            assert(frame_enc(fr, i * fw_l(l), p, l, st[i]));
            assert(i * fw_l(l) + fw_l(l) <= st.len() * fw_l(l));
            lemma_frame_keep(fr, fr2, i * fw_l(l), p, l, st[i]);
        } else {
            assert(s2[i] == ch);
        }
    }
}

/// The stack with its top frame popped, and that frame.
pub(crate) proof fn lemma_stack_pop(fr: Seq<int>, p: Program<u8>, l: BtLay, st: Seq<ChoiceC>)
    requires
        stack_enc(fr, p, l, st),
        st.len() >= 1,
    ensures
        stack_enc(fr, p, l, st.drop_last()),
        frame_enc(fr, (st.len() - 1) * fw_l(l), p, l, st.last()),
{
    let s2 = st.drop_last();
    assert forall|i: int| 0 <= i < s2.len() implies #[trigger] frame_enc(fr, i * fw_l(l), p, l, s2[i]) by {
        assert(s2[i] == st[i]);
        assert(frame_enc(fr, i * fw_l(l), p, l, st[i]));
    }
    let t = st.len() - 1;
    assert(frame_enc(fr, t * fw_l(l), p, l, st[t]));
}

// ---- The variables ----

/// [`vars_enc`] as the variables' words.
pub(crate) proof fn lemma_enc_words(blk: Seq<int>, l: BtLay, cfg: Config)
    requires
        vars_enc(blk, l, cfg),
    ensures
        vars_fit(l, cfg),
        V0 + nv(l) <= blk.len(),
        forall|j: int| 0 <= j < nv(l) ==> #[trigger] blk[V0 + j] == var_word(l, cfg, j),
{
    assert forall|j: int| 0 <= j < nv(l) implies #[trigger] blk[V0 + j] == var_word(l, cfg, j) by {
        if j < l.nslots {
        } else if j < l.nslots + l.nregs {
            let r = j - l.nslots;
            assert(blk[V0 + l.nslots + r] == cfg.regs[r]);
        } else if j == l.nslots + l.nregs {
            assert(V0 + j == vstart(l));
        } else {
            assert(V0 + j == super::btsim::vmark(l));
        }
    }
}

/// The variables' words as [`vars_enc`].
pub(crate) proof fn lemma_words_enc(blk: Seq<int>, l: BtLay, cfg: Config)
    requires
        vars_fit(l, cfg),
        V0 + nv(l) <= blk.len(),
        forall|j: int| 0 <= j < nv(l) ==> #[trigger] blk[V0 + j] == var_word(l, cfg, j),
        l.nslots >= 0,
        l.nregs >= 0,
    ensures
        vars_enc(blk, l, cfg),
{
    assert forall|j: int| 0 <= j < l.nslots implies #[trigger] blk[V0 + j] == enc_slot(cfg.slots[j]) by {
        assert(blk[V0 + j] == var_word(l, cfg, j));
    }
    assert forall|r: int| 0 <= r < l.nregs implies #[trigger] blk[V0 + l.nslots + r] == cfg.regs[r] by {
        let j = l.nslots + r;
        assert(blk[V0 + j] == var_word(l, cfg, j));
        assert(V0 + j == V0 + l.nslots + r);
    }
    let j = l.nslots + l.nregs;
    assert(blk[V0 + j] == var_word(l, cfg, j));
    if l.mark {
        let jm = j + 1;
        assert(blk[V0 + jm] == var_word(l, cfg, jm));
        assert(V0 + jm == super::btsim::vmark(l));
    }
}

/// A state's variables are a configuration's moved to another place.
pub(crate) proof fn lemma_moved_vars(blk: Seq<int>, l: BtLay, cfg: Config, pc: int, pos: int)
    requires
        vars_enc(blk, l, cfg),
    ensures
        vars_enc(blk, l, moved(cfg, pc, pos)),
        forall|j: int| #[trigger] var_word(l, moved(cfg, pc, pos), j) == var_word(l, cfg, j),
        vars_fit(l, cfg) == vars_fit(l, moved(cfg, pc, pos)),
{
}

/// The block's variables changed, its other words kept: what
/// [`rel_core`] reads of it holds still.
pub(crate) proof fn lemma_core_vars(
    c: Bm,
    d: Bm,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    st: Seq<ChoiceC>,
)
    requires
        rel_nl(c, mem, p, l, v, st),
        same_but_vars(d.blk, c.blk, l),
        forall|j: int| 0 <= j < d.blk.len() ==> 0 <= #[trigger] d.blk[j] < m64(),
        d.fr == c.fr,
        regs_ok(d.m),
        forall|r: int| 0 <= r < 32 && r != 2 && r != 9 && r != 10 && r != 11 && r != 13 && r != 14 && r != 15 && r != 16 && r != 17 ==> #[trigger] d.m.x[r]
            == c.m.x[r],
    ensures
        rel_nl(d, mem, p, l, v, st),
        // BT-link S2: the link's word is no variable's.
        rel_core(c, mem, p, l, v, st) ==> rel_core(d, mem, p, l, v, st),
        l.rec ==> d.blk[super::btsim::blink(l)] == c.blk[super::btsim::blink(l)],
{
    if l.rec {
        super::btlink::lemma_link_in(c, mem, p, l, v, st);
        assert(!(V0 <= super::btsim::blink(l) < V0 + nv(l)));
    }
    assert(d.m.x[1] == c.m.x[1] && d.m.x[4] == c.m.x[4] && d.m.x[6] == c.m.x[6] && d.m.x[7] == c.m.x[7]);
    assert forall|j: int| 0 <= j < l.data.len() implies #[trigger] d.blk[super::btsim::d0(l) + j] == l.data[j] by {
        let w = super::btsim::d0(l) + j;
        assert(0 <= w < c.blk.len() && !(V0 <= w < V0 + nv(l)));
        assert(c.blk[super::btsim::d0(l) + j] == l.data[j]);
    }
    assert(d.blk[super::btenc::B_OFFSET as int] == c.blk[super::btenc::B_OFFSET as int]);
    assert(d.blk[super::btenc::B_NOTEMPTY as int] == c.blk[super::btenc::B_NOTEMPTY as int]);
    assert(d.blk[super::btenc::B_NOTEMPTY_ATSTART as int] == c.blk[super::btenc::B_NOTEMPTY_ATSTART as int]);
    assert(d.blk[super::btenc::B_ENDANCHORED as int] == c.blk[super::btenc::B_ENDANCHORED as int]);
    assert(d.blk[super::btenc::B_NOTBOL as int] == c.blk[super::btenc::B_NOTBOL as int]);
    assert(d.blk[super::btenc::B_NOTEOL as int] == c.blk[super::btenc::B_NOTEOL as int]);
    assert(d.blk[super::btenc::B_FLOOR as int] == c.blk[super::btenc::B_FLOOR as int]);
    assert(d.blk[B_AT as int] == c.blk[B_AT as int]);
    assert(d.blk[B_HI as int] == c.blk[B_HI as int]);
    assert(d.blk[B_UNSET as int] == c.blk[B_UNSET as int]);
    assert(d.blk[B_ZERO as int] == c.blk[B_ZERO as int]);
    if l.mark {
        lemma_blast_vars(c.blk, d.blk, l, mem.last);
    }
}

// ---- The VM's steps ----

/// `vm_run_c`'s step at a local item.
proof fn lemma_vm_item(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        local_item(p.insts@[cfg.pc]),
    ensures
        run_t(p, l, v, mem, cfg, st, f) == match local_item_spec(p, v.s, cfg.pos, p.insts@[cfg.pc]) {
            Some(e) => run_t(p, l, v, mem, moved(cfg, cfg.pc + 1, e), st, (f - 1) as nat),
            None => back_t(p, l, v, mem, st, (f - 1) as nat),
        },
{
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_back_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_rep_csm, 1);
}

/// `vm_run_c`'s step at a state item.
proof fn lemma_vm_state(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        state_inst(p.insts@[cfg.pc]),
    ensures
        run_t(p, l, v, mem, cfg, st, f) == match state_step(p.insts@[cfg.pc], cfg) {
            Some(n) => run_t(p, l, v, mem, n, st, (f - 1) as nat),
            None => None,
        },
{
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_back_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_rep_csm, 1);
}

/// `vm_run_c`'s step at `Match`.
proof fn lemma_vm_match(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
        p.insts@[cfg.pc] is Match,
    ensures
        run_t(p, l, v, mem, cfg, st, f) == if match_ok(state_view(v, cfg), cfg.pos) {
            found_t(mem, cfg)
        } else {
            back_t(p, l, v, mem, st, (f - 1) as nat)
        },
{
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_back_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_rep_csm, 1);
}

/// `vm_run_c`'s step at `Split`, `Jump` and `Fail`.
proof fn lemma_vm_ctl(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, cfg: Config, st: Seq<ChoiceC>, f: nat)
    requires
        f >= 1,
        0 <= cfg.pc < p.insts@.len(),
    ensures
        p.insts@[cfg.pc] matches Inst::Split { first, second } ==> run_t(p, l, v, mem, cfg, st, f) == run_t(
            p,
            l,
            v,
            mem,
            moved(cfg, first as int, cfg.pos),
            st.push(ChoiceC::At(moved(cfg, second as int, cfg.pos))),
            (f - 1) as nat,
        ),
        p.insts@[cfg.pc] matches Inst::Jump(t) ==> run_t(p, l, v, mem, cfg, st, f) == run_t(
            p,
            l,
            v,
            mem,
            moved(cfg, t as int, cfg.pos),
            st,
            (f - 1) as nat,
        ),
        p.insts@[cfg.pc] is Fail ==> run_t(p, l, v, mem, cfg, st, f) == back_t(p, l, v, mem, st, (f - 1) as nat),
        // A callout point (BT-callout-nop, #1831): on at the same position.
        p.insts@[cfg.pc] is Callout ==> run_t(p, l, v, mem, cfg, st, f) == run_t(
            p,
            l,
            v,
            mem,
            moved(cfg, cfg.pc + 1, cfg.pos),
            st,
            (f - 1) as nat,
        ),
{
    reveal_with_fuel(crate::vm::spec_csm::vm_run_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_back_csm, 1);
    reveal_with_fuel(crate::vm::spec_csm::vm_rep_csm, 1);
}

/// `vm_back_c` with no choice point: no match.
pub(crate) proof fn lemma_vm_back_none(p: Program<u8>, l: BtLay, v: AttemptView<u8>, mem: BMem, f: nat)
    ensures
        back_t(p, l, v, mem, Seq::<ChoiceC>::empty(), f) == nomatch_t(mem),
{
    reveal_with_fuel(crate::vm::spec_csm::vm_back_csm, 1);
}

// ---- The code's layout ----

/// What [`bt_code`] says of instruction `k`'s template: its charge at its
/// head, its body past it, ending at the next head.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_body_code(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int)
    requires
        bt_code(is, p, l),
        0 <= k < p.insts@.len(),
    ensures
        ({
            let h = l.heads[k];
            let q = h + chg_len(l.chg[k]);
            let b = body_insns(p, l, k, q);
            &&& at_code(is, h, chg_insns(h, l.chg[k]))
            &&& at_code(is, q, b)
            &&& 0 <= h && q + b.len() <= is.len()
            &&& k + 1 < p.insts@.len() ==> l.heads[k + 1] == q + b.len()
            &&& chg_insns(h, l.chg[k]).len() == chg_len(l.chg[k])
        }),
{
    let h = l.heads[k];
    let c = chg_insns(h, l.chg[k]);
    let q = h + chg_len(l.chg[k]);
    let b = body_insns(p, l, k, q);
    reveal(tmpl);
    assert(tmpl(p, l, k) == c + b);
    assert(c.len() == chg_len(l.chg[k]));
    lemma_at_code_split(is, h, c, b);
    if k + 1 < p.insts@.len() {
        assert(l.heads[k + 1] == l.heads[k] + tmpl(p, l, k).len());
    }
}

/// Every head is past the prologue.
pub(crate) proof fn lemma_heads_ge(is: Seq<Insn>, p: Program<u8>, l: BtLay, k: int)
    requires
        bt_code(is, p, l),
        0 <= k < p.insts@.len(),
    ensures
        l.heads[k] >= super::btsim::head0_pc(),
    decreases k,
{
    if k > 0 {
        let j = k - 1;
        lemma_heads_ge(is, p, l, j);
        assert(l.heads[j + 1] == l.heads[j] + tmpl(p, l, j).len());
    }
}

/// The head after a callout point charges (BT-callout-nop, #1831): a
/// callout point is not straight, so nothing charged ahead covers it.
pub(crate) proof fn lemma_charges_co(p: Program<u8>, l: BtLay, k: int)
    requires
        charges_ok(p, l),
        0 <= k,
        k + 1 < p.insts@.len(),
        p.insts@[k] is Callout,
    ensures
        l.chg[k + 1] > 0,
{
    reveal(charges_ok);
    assert(0 <= l.chg[k + 1]);
    assert(!straight(p.insts@[k + 1 - 1]));
}

/// [`bt_code`]'s facts about the charges.
pub(crate) proof fn lemma_charges(p: Program<u8>, l: BtLay, k: int)
    requires
        charges_ok(p, l),
        0 <= k < p.insts@.len(),
    ensures
        0 <= l.chg[k] < 0x1000,
        1 <= l.pre[k],
        l.chg[k] > 0 ==> l.pre[k] == l.chg[k],
        k + 1 < p.insts@.len() && l.chg[k + 1] == 0 ==> l.pre[k + 1] == l.pre[k] - 1,
        forall|t: int| 0 <= t < p.insts@.len() && goes_to(p.insts@[k], k, t) ==> l.chg[t] > 0,
{
    reveal(charges_ok);
    if k + 1 < p.insts@.len() {
        assert(0 <= l.chg[k + 1]);
    }
    assert forall|t: int| 0 <= t < p.insts@.len() && goes_to(p.insts@[k], k, t) implies l.chg[t] > 0 by {
        assert(goes_to(p.insts@[k], k, t));
    }
}


// ---- The templates' steps ----

/// `w` lands from `c` standing for `t`, maybe in no step.
pub(crate) open spec fn lands_after(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    w: Way,
    t: BtT,
) -> bool {
    exec_b(is, c, mem, w.j) == Some(w.e) && lands(is, mem, p, l, v, w.e, w.nx, t)
}

/// The head's charge ([`chg_insns`]): on to the body with the block's
/// calls paid, or the bail exit; nothing for a head inside a block.
pub(crate) proof fn lemma_head_charge(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
) -> (r: (nat, Bm))
    requires
        bt_code(is, p, l),
        at_head(c, mem, p, l, v, cfg, st, f),
    ensures
        exec_b(is, c, mem, r.0) == Some(r.1),
        r.1.m.pc == bail_pc() || at_body(r.1, mem, p, l, v, cfg, st, f),
        regs_ok(r.1.m),
        l.chg[cfg.pc] > 0 ==> r.0 >= 1,
        l.chg[cfg.pc] == 0 ==> r.0 == 0 && r.1 == c,
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, r.0),
        r.1.m.x[1] == c.m.x[1],
{
    let k = cfg.pc;
    let h = l.heads[k];
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    if l.chg[k] > 0 {
        let (j, d) = lemma_charge(is, c, mem, h, l.chg[k]);
        assert(d.m.x[1] == c.m.x[1]);
        if d.m.pc == bail_pc() {
            return (j, d);
        }
        assert(w32(c.m.x[8]) >= l.chg[k]);
        vstd::arithmetic::div_mod::lemma_small_mod(d.m.x[8] as nat, 0x1_0000_0000nat);
        assert(w32(d.m.x[8]) <= mem.k);
        assert(d.m.x[1] == c.m.x[1] && d.m.x[2] == c.m.x[2] && d.m.x[4] == c.m.x[4] && d.m.x[6] == c.m.x[6]
            && d.m.x[7] == c.m.x[7]);
        (j, d)
    } else {
        assert(exec_b(is, c, mem, 0) == Some(c));
        (0, c)
    }
}

/// The bail class is the units at or above 0x80 ([`bt_code`]'s clause).
pub(crate) open spec fn bail_high(l: BtLay) -> bool {
    l.bail ==> forall|u: int| 0 <= u < 256 ==> (#[trigger] in_b(l, u) <==> u >= 0x80)
}

/// A local item's tests that read no unit of the bail class read its
/// unit below 0x80 ([`item_reads`]), and `.` that matched the unit
/// after it, which its peek reads (`btsim::peek_insns`).
pub(crate) proof fn lemma_item_reads(p: Program<u8>, l: BtLay, inst: Inst, s: Seq<u8>, pos: int)
    requires
        l.bail,
        bail_high(l),
        item_ok(p, inst, true),
        0 <= pos,
        !super::btrun::units_bail(p, l, inst, s, pos, 0),
        (inst is Any || inst is AnyNotNewline) && local_item_spec(p, s, pos, inst) is Some && pos + 1 < s.len() ==> !in_b(
            l,
            s[pos + 1] as int,
        ),
    ensures
        item_reads(p, s, pos, inst),
{
    if (inst is Any || inst is AnyNotNewline) && local_item_spec(p, s, pos, inst) is Some && pos + 1 < s.len() {
        let u = s[pos + 1] as int;
        assert(0 <= u < 256);
        assert(!in_b(l, u));
    }
    if !(inst is Literal) && pos < s.len() {
        assert(item_units(p, inst) == 1);
        assert(pos + 0 == pos);
        let u = s[pos] as int;
        assert(0 <= u < 256);
        assert(!in_b(l, u));
    }
    if let Inst::Literal(i) = inst {
        if let Some(e) = local_item_spec(p, s, pos, inst) {
            let lit = p.literals@[i as int]@;
            reveal(crate::vm::spec::literal_spec);
            assert(e == pos + lit.len());
            assert(super::btrun::units_hold(p, inst, s, pos, 0)) by {
                assert forall|jj: int| 0 <= jj < item_units(p, inst) implies 0 <= #[trigger] (pos + jj) < s.len() && unit_ok(
                    p,
                    inst,
                    jj,
                    s[pos + jj] as int,
                ) by {
                    assert(s.subrange(pos, pos + lit.len())[jj] == s[pos + jj]);
                }
            }
            lemma_units_ascii(p, l, inst, s, pos, 0);
            assert forall|k: int| pos <= k < e implies #[trigger] super::btutf::ascii_at(s, k) by {
                assert(super::btutf::ascii_at(s, pos + (k - pos)));
            }
        }
    }
}

/// Unit tests `j..` of a local item that all pass and reach no unit of the
/// bail class read units below 0x80 ([`bail_high`]).
proof fn lemma_units_ascii(p: Program<u8>, l: BtLay, inst: Inst, s: Seq<u8>, pos: int, j: int)
    requires
        l.bail,
        bail_high(l),
        0 <= pos,
        0 <= j,
        !super::btrun::units_bail(p, l, inst, s, pos, j),
        super::btrun::units_hold(p, inst, s, pos, j),
    ensures
        forall|i: int| j <= i < item_units(p, inst) ==> #[trigger] super::btutf::ascii_at(s, pos + i),
    decreases item_units(p, inst) - j,
{
    if j < item_units(p, inst) {
        assert(0 <= pos + j < s.len());
        let u = s[pos + j] as int;
        assert(0 <= u < 256);
        assert(unit_ok(p, inst, j, u));
        assert(!in_b(l, u));
        lemma_units_ascii(p, l, inst, s, pos, j + 1);
        assert forall|i: int| j <= i < item_units(p, inst) implies #[trigger] super::btutf::ascii_at(s, pos + i) by {
            if i > j {
                assert(j + 1 <= i);
            }
        }
    }
}

/// `.`'s peek past its unit test (`btsim::peek_insns`), the item taken to
/// `e`: to the bail exit at a unit of the bail class there, else on at
/// the next head, `.`'s reads below 0x80.
#[verifier::spinoff_prover]
proof fn lemma_body_peek(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    cfg: Config,
    st: Seq<ChoiceC>,
    f: nat,
    j: nat,
    d: Bm,
    e: int,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        at_body(c, mem, p, l, v, cfg, st, f),
        item_ok(p, p.insts@[cfg.pc], true),
        peeks(p.insts@[cfg.pc], l.bail),
        f >= 1,
        cfg.pc + 1 < p.insts@.len(),
        !super::btrun::units_bail(p, l, p.insts@[cfg.pc], mem.subj, c.m.x[2], 0),
        local_item_spec(p, v.s, c.m.x[2], p.insts@[cfg.pc]) == Some(e),
        e == c.m.x[2] + 1,
        e <= mem.subj.len(),
        j >= 1,
        exec_b(is, c, mem, j) == Some(d),
        d.m.x[2] == e,
        kept29(d, c),
        at_code(is, d.m.pc, pk_insns(p.insts@[cfg.pc], d.m.pc, l.ncl, l.bail)),
        l.heads[cfg.pc + 1] == d.m.pc + pk_insns(p.insts@[cfg.pc], d.m.pc, l.ncl, l.bail).len(),
        run_t(p, l, v, mem, cfg, st, f) == run_t(p, l, v, mem, moved(cfg, cfg.pc + 1, e), st, (f - 1) as nat),
        reads_ascii(p, v, cfg, st, f) == (item_reads(p, v.s, c.m.x[2], p.insts@[cfg.pc]) && reads_ascii(
            p,
            v,
            moved(cfg, cfg.pc + 1, e),
            st,
            (f - 1) as nat,
        )),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, j) ==> super::btscs::x1_kept(is, c, mem, w.j),
{
    let k = cfg.pc;
    let inst = p.insts@[k];
    let x2 = c.m.x[2];
    let to = d.m.pc;
    lemma_charges(p, l, k);
    lemma_charges(p, l, k + 1);
    let f1 = (f - 1) as nat;
    assert(pk_insns(inst, to, l.ncl, l.bail) == peek_insns(to, l.ncl, l.bail));
    let (j2, d2) = super::btrun::lemma_peek_run(is, d, mem, to, l.ncl, l.bail);
    lemma_then(is, c, d, d2, mem, j, j2);
    if super::btscs::x1_kept(is, c, mem, j) {
        super::btscs::lemma_x1_then(is, c, d, mem, j, j2);
    }
    if d2.m.pc == b3_pc() {
        return Way { j: j + j2, e: d2, nx: Nx::B3 };
    }
    if e < mem.subj.len() {
        assert(mem.subj[e] < 0x80);
        assert(!in_b(l, mem.subj[e] as int));
    }
    lemma_item_reads(p, l, inst, mem.subj, x2);
    let n2 = moved(cfg, k + 1, e);
    lemma_moved_vars(c.blk, l, cfg, k + 1, e);
    lemma_core_vars(c, d2, mem, p, l, v, st);
    assert(d2.m.x[8] == c.m.x[8]);
    assert(rel_core(d2, mem, p, l, v, st));
    assert(d2.m.pc == l.heads[n2.pc]);
    assert(vars_enc(d2.blk, l, n2));
    assert(w32(d2.m.x[8]) + pend(l, n2.pc) <= f1);
    assert(at_head(d2, mem, p, l, v, n2, st, f1));
    Way { j: j + j2, e: d2, nx: Nx::Head(n2, st, f1) }
}

/// A local item's body ([`units_insns`], then `.`'s peek in a program with
/// the bail class): to the next head where `local_item_spec` says the item
/// ends, else to the backtrack routine; to the bail exit at a unit of the
/// bail class it reads. On a prover of its own: the module's shared query
/// took it past its rlimit once BT-ref-iU's read set was beside #1681's
/// length check.
#[verifier::spinoff_prover]
proof fn lemma_body_item(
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
        item_ok(p, p.insts@[cfg.pc], true),
        super::btsim::sets_ok(p, l, p.insts@[cfg.pc], l.ins[cfg.pc]),
        body_insns(p, l, cfg.pc, c.m.pc) == units_insns(
            c.m.pc,
            l.ins[cfg.pc],
            0,
            l.ncl,
            super::btnarrow::ibail(p, l, cfg.pc),
            l.back,
        ) + pk_insns(
            p.insts@[cfg.pc],
            c.m.pc + units_insns(c.m.pc, l.ins[cfg.pc], 0, l.ncl, super::btnarrow::ibail(p, l, cfg.pc), l.back).len(),
            l.ncl,
            l.bail,
        ),
        falls(p, cfg.pc),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, w.j),
{
    // The body's words are the `requires`' (BT-reflist's arm of
    // `body_insns` took this query past its rlimit).
    hide(body_insns);
    // The frames' encoding and the item's kinds pass through whole (BT-prop
    // beside BT-reflist-i took this query past its rlimit).
    hide(stack_enc);
    hide(super::btsim::item_ok);
    hide(super::btsim::unit_ok);
    // BT-napl: an item has none of `btnapl`'s templates or frames.
    hide(super::btnapl::own_n);
    hide(super::btnapl::closed_fr);
    hide(super::btnapl::napl_at);
    // BT-lbu-c: an item is no group (its lookbehind start's wide arm took
    // this query past its rlimit headroom).
    hide(super::btsim::group_insns);
    hide(super::btsim::gwide);
    // BT-narrow: whether the tests bailed is `lemma_item`'s answer.
    hide(super::btrun::units_bail);
    let k = cfg.pc;
    let q = c.m.pc;
    let inst = p.insts@[k];
    assert(local_item(inst) && super::btsim::item_units(p, inst) >= 1) by {
        reveal(super::btsim::item_ok);
    }
    let sets = l.ins[k];
    // The tests' bail compare: none for a narrow item (BT-narrow).
    let bb = super::btnarrow::ibail(p, l, k);
    super::btnarrow::lemma_ibail_item(p, l, k);
    let ub = units_insns(q, sets, 0, l.ncl, bb, l.back);
    let pk = pk_insns(inst, q + ub.len(), l.ncl, l.bail);
    let x2 = c.m.x[2];
    lemma_body_code(is, p, l, k);
    lemma_at_code_split(is, q, ub, pk);
    lemma_charges(p, l, k);
    assert(k + 1 < p.insts@.len());
    lemma_charges(p, l, k + 1);
    // The tests' first word, and the backtrack routine's (each on a query
    // of its own: VS-scs's view fields, then BT-narrow's flag, took this
    // query past its headroom).
    super::btnarrow::lemma_units_first(is, q, sets, l.ncl, bb, l.back);
    super::btnarrow::lemma_back_first(is, p, l);
    lemma_item(is, c, mem, p, l, inst, sets, q, bb, l.back);
    // A unit of the bail class read: the bail exit, at least one step on
    // (the template's first word is not the prologue's bail exit's).
    if super::btrun::units_bail_i(p, l, bb, inst, mem.subj, x2, 0) {
        // BT-scs: the witness with x1 kept (`btscs::reach29x_any`).
        let j = choose|j: nat|
            #[trigger] exec_b(is, c, mem, j) matches Some(d) && d.m.pc == b3_pc() && kept29(d, c) && super::btscs::x1_kept(
                is,
                c,
                mem,
                j,
            );
        let d = exec_b(is, c, mem, j)->0;
        if j == 0 {
            assert(exec_b(is, c, mem, 0) == Some(c));
            lemma_at(is, 0, prologue_insns(l), 6);
        }
        return Way { j, e: d, nx: Nx::B3 };
    }
    lemma_item_spec(p, inst, mem.subj, x2);
    lemma_vm_item(p, l, v, mem, cfg, st, f);
    lemma_reads_item(p, v, cfg, st, f);
    let f1 = (f - 1) as nat;
    match local_item_spec(p, v.s, x2, inst) {
        Some(e) => {
            let to = q + ub.len();
            // BT-scs: the witness with x1 kept (`btscs::reach29x`).
            let j = choose|j: nat|
                #[trigger] exec_b(is, c, mem, j) matches Some(d) && d.m.pc == to && d.m.x[2] == e && kept29(d, c)
                    && super::btscs::x1_kept(is, c, mem, j);
            let d = exec_b(is, c, mem, j)->0;
            if j == 0 {
                assert(exec_b(is, c, mem, 0) == Some(c));
            }
            let u = super::btsim::item_units(p, inst);
            assert(super::btrun::units_hold(p, inst, mem.subj, x2, 0));
            let jj = u - 1;
            assert(0 <= x2 + jj < mem.subj.len());
            let n2 = moved(cfg, k + 1, e);
            lemma_moved_vars(c.blk, l, cfg, k + 1, e);
            if peeks(inst, l.bail) {
                assert(e == x2 + 1);
                assert(j >= 1);
                return lemma_body_peek(is, mem, p, l, v, c, cfg, st, f, j, d, e);
            }
            if l.bail {
                super::btnarrow::lemma_item_reads_n(p, l, bb, inst, mem.subj, x2);
            }
            assert(pk.len() == 0);
            lemma_core_vars(c, d, mem, p, l, v, st);
            assert(d.m.x[8] == c.m.x[8]);
            assert(at_head(d, mem, p, l, v, n2, st, f1));
            Way { j, e: d, nx: Nx::Head(n2, st, f1) }
        },
        None => {
            if l.bail {
                super::btnarrow::lemma_item_reads_n(p, l, bb, inst, mem.subj, x2);
            }
            // BT-scs: the witness with x1 kept (`btscs::reach29x_any`).
            let j = choose|j: nat|
                #[trigger] exec_b(is, c, mem, j) matches Some(d) && d.m.pc == l.back && kept29(d, c) && super::btscs::x1_kept(
                    is,
                    c,
                    mem,
                    j,
                );
            let d = exec_b(is, c, mem, j)->0;
            if j == 0 {
                assert(exec_b(is, c, mem, 0) == Some(c));
            }
            lemma_core_vars(c, d, mem, p, l, v, st);
            Way { j, e: d, nx: Nx::Back(st, f1) }
        },
    }
}

/// A state item's body ([`state_insns`]): to the next head with
/// `state_step`'s state in the variables, or the bail exit.
proof fn lemma_body_state(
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
        state_inst(p.insts@[cfg.pc]),
        !(p.insts@[cfg.pc] is RegIncr),
        body_insns(p, l, cfg.pc, c.m.pc) == state_insns(p, l, cfg.pc, c.m.pc),
        falls(p, cfg.pc),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, w.j),
{
    let k = cfg.pc;
    let q = c.m.pc;
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    assert(k + 1 < p.insts@.len());
    lemma_charges(p, l, k + 1);
    assert(inst_ok(p, l, k));
    let (j, d) = lemma_state(is, c, mem, p, l, k, q, cfg);
    if d.m.pc == bail_pc() {
        return Way { j, e: d, nx: Nx::Bail };
    }
    let n2 = state_step(p.insts@[k], cfg)->0;
    assert(d.m.x[8] == c.m.x[8]);
    lemma_core_vars(c, d, mem, p, l, v, st);
    lemma_vm_state(p, l, v, mem, cfg, st, f);
    lemma_reads_state(p, v, cfg, st, f);
    let f1 = (f - 1) as nat;
    assert(at_head(d, mem, p, l, v, n2, st, f1));
    Way { j, e: d, nx: Nx::Head(n2, st, f1) }
}

/// A slot word read back is the slot.
pub(crate) proof fn lemma_dec_slots(blk: Seq<int>, l: BtLay, cfg: Config)
    requires
        vars_enc(blk, l, cfg),
        l.nslots >= 0,
    ensures
        Seq::new(l.nslots as nat, |j: int| dec_slot(blk[V0 + j])) =~= cfg.slots,
{
    assert forall|j: int| 0 <= j < l.nslots implies dec_slot(blk[V0 + j]) == cfg.slots[j] by {
        assert(blk[V0 + j] == enc_slot(cfg.slots[j]));
        if let Some(x) = cfg.slots[j] {
            assert(x < 0x8000_0000_0000_0000);
        }
    }
}

/// The match's body ([`match_insns`]): status 1 and the VM's match where
/// `match_ok` takes the position, else the backtrack routine.
proof fn lemma_body_match(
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
        p.insts@[cfg.pc] is Match,
        body_insns(p, l, cfg.pc, c.m.pc) == match_insns(c.m.pc, l),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, w.j),
{
    let k = cfg.pc;
    let q = c.m.pc;
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    let (j, d) = lemma_match(is, c, mem, q, l, v, cfg);
    lemma_vm_match(p, l, v, mem, cfg, st, f);
    lemma_reads_ctl(p, v, cfg, st, f);
    if match_ok(state_view(v, cfg), cfg.pos) {
        let b2 = c.blk.update(B_END as int, c.m.x[2]);
        assert(d.blk == b2);
        assert(b2[vstart(l)] == c.blk[vstart(l)]);
        lemma_dec_slots(c.blk, l, cfg);
        assert forall|i: int| 0 <= i < l.nslots implies #[trigger] b2[V0 + i] == c.blk[V0 + i] by {}
        assert(Seq::new(l.nslots as nat, |i: int| dec_slot(b2[V0 + i])) =~= Seq::new(
            l.nslots as nat,
            |i: int| dec_slot(c.blk[V0 + i]),
        ));
        assert(found_of(d.blk, l) == (cfg.start, cfg.pos, cfg.slots));
        assert(d.blk[B_AT as int] == c.blk[B_AT as int]);
        if l.mark {
            // BT-mark part 3: the match's marks, the mark variable's and
            // `B_LAST`'s, which the match's template leaves.
            reveal(blast_ok);
            reveal(ret_marks);
            assert(d.blk[super::btsim::vmark(l)] == c.blk[super::btsim::vmark(l)]);
            assert(d.blk[blast(l)] == c.blk[blast(l)]);
            lemma_dec_mark(cfg.mark);
            lemma_dec_mark(mem.last);
            assert(ret_marks(d, l, run_t(p, l, v, mem, cfg, st, f)));
        }
        Way { j, e: d, nx: Nx::Ret }
    } else {
        lemma_core_vars(c, d, mem, p, l, v, st);
        Way { j, e: d, nx: Nx::Back(st, (f - 1) as nat) }
    }
}

/// The frame a push writes keeps the words below it, and every word
/// 64-bit.
pub(crate) proof fn lemma_push_fr(c: Bm, fr2: Seq<int>, b: int, s: int, l: BtLay)
    requires
        fr2 == push_fr(c.fr, b, s, c.m.x[2], c.m.x[14], c.m.x[13], c.blk, nv(l)),
        regs_ok(c.m),
        0 <= s < 0x400,
        0 <= nv(l),
        0 <= b <= c.fr.len(),
        V0 + nv(l) <= c.blk.len(),
        forall|i: int| 0 <= i < c.fr.len() ==> 0 <= #[trigger] c.fr[i] < m64(),
        forall|j: int| 0 <= j < c.blk.len() ==> 0 <= #[trigger] c.blk[j] < m64(),
    ensures
        fr2.len() == c.fr.len(),
        forall|i: int| 0 <= i < c.fr.len() ==> 0 <= #[trigger] fr2[i] < m64(),
        forall|i: int| 0 <= i < b ==> #[trigger] fr2[i] == c.fr[i],
{
    assert forall|i: int| 0 <= i < c.fr.len() implies 0 <= #[trigger] fr2[i] < m64() by {
        if b + 4 <= i < b + 4 + nv(l) {
            assert(0 <= V0 + (i - b - 4) < c.blk.len());
        }
    }
}

/// A `Split`'s body ([`ctl_insns`]): its second's frame pushed, then on
/// to its first; or the bail exit.
proof fn lemma_body_split(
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
        p.insts@[cfg.pc] is Split,
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
        // BT-scs: x1 is kept up to the landing (main's (A)).
        super::btscs::x1_kept(is, c, mem, w.j),
{
    let k = cfg.pc;
    let q = c.m.pc;
    let n = p.insts@.len() as int;
    let pos = cfg.pos;
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    if let Inst::Split { first, second } = p.insts@[k] {
        let s = l.site[k];
        assert(0 <= s < nsites(l) && l.sitek[s] == k);
        let fw = fw_l(l);
        let b = st.len() * fw;
        lemma_fw(l, st.len() as int);
        let ps = push_insns(q, s, l);
        let tl = if first as int != k + 1 {
            seq![super::btsim::b_to(q + push_len(l), l.heads[first as int])]
        } else {
            seq![]
        };
        assert(body_insns(p, l, k, q) == ps + tl);
        lemma_at_code_split(is, q, ps, tl);
        super::btrun::lemma_snap_len(0, nv(l));
        assert(ps.len() == push_len(l));
        assert(8 * c.fr.len() >= 8 * b);
        let (j1, d1) = lemma_push(is, c, mem, q, s, l, b);
        if d1.m.pc == bail_pc() {
            return Way { j: j1, e: d1, nx: Nx::Bail };
        }
        let fr2 = d1.fr;
        lemma_push_fr(c, fr2, b, s, l);
        // The frame pushed.
        let y = moved(cfg, second as int, pos);
        lemma_enc_words(c.blk, l, cfg);
        lemma_moved_vars(c.blk, l, cfg, second as int, pos);
        assert(8 * (b + fw) <= 8 * c.fr.len());
        assert forall|jv: int| 0 <= jv < nv(l) implies #[trigger] fr2[b + 4 + jv] == var_word(l, y, jv) by {
            assert(fr2[b + 4 + jv] == c.blk[V0 + jv]);
        }
        assert(frame_enc(fr2, b, p, l, ChoiceC::At(y)));
        lemma_stack_push(c.fr, fr2, p, l, st, ChoiceC::At(y));
        super::btlink::lemma_link_push_nr(c.blk[super::btsim::blink(l)], c.fr, fr2, mem.frames, p, l, st, ChoiceC::At(y));
        let st2 = st.push(ChoiceC::At(y));
        // On to the first.
        let (j, e) = if first as int != k + 1 {
            lemma_at(is, q + push_len(l), tl, 0);
            lemma_s_b(is, d1, mem, l.heads[first as int]);
            let e = exec_b(is, d1, mem, 1)->0;
            lemma_then(is, c, d1, e, mem, j1, 1);
            super::btscs::lemma_x1_more(is, c, mem, j1, d1);
            ((j1 + 1) as nat, e)
        } else {
            (j1, d1)
        };
        assert(e.m.pc == l.heads[first as int]);
        assert(goes_to(p.insts@[k], k, first as int));
        let f1 = (f - 1) as nat;
        let n2 = moved(cfg, first as int, pos);
        lemma_moved_vars(c.blk, l, cfg, first as int, pos);
        assert(e.m.x[1] == c.m.x[1] && e.m.x[2] == c.m.x[2] && e.m.x[4] == c.m.x[4] && e.m.x[7] == c.m.x[7]
            && e.m.x[8] == c.m.x[8]);
        assert(st2.len() * fw == b + fw);
        super::btscs::lemma_rs_inv_push(l, st, v.whole.len() as int, ChoiceC::At(y));
        assert(rel_core(e, mem, p, l, v, st2));
        assert(at_head(e, mem, p, l, v, n2, st2, f1));
        lemma_reads_ctl(p, v, cfg, st, f);
        lemma_vm_ctl(p, l, v, mem, cfg, st, f);
        Way { j, e, nx: Nx::Head(n2, st2, f1) }
    } else {
        Way { j: 0, e: c, nx: Nx::Bail }
    }
}

/// A `Jump`'s or `Fail`'s body ([`ctl_insns`]): on to the target, or the
/// backtrack routine; no step for a jump to the next head.
proof fn lemma_body_jf(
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
        p.insts@[cfg.pc] is Jump || p.insts@[cfg.pc] is Fail || p.insts@[cfg.pc] is Callout,
    ensures
        lands_after(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        w.j >= 1 || (p.insts@[cfg.pc] matches Inst::Jump(t) && t == cfg.pc + 1) || p.insts@[cfg.pc] is Callout,
        l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
        // BT-scs: x1 is kept up to the landing (main's (A)): one step at
        // most.
        w.j <= 1,
{
    let k = cfg.pc;
    let q = c.m.pc;
    let pos = cfg.pos;
    lemma_body_code(is, p, l, k);
    lemma_charges(p, l, k);
    assert(inst_ok(p, l, k));
    reveal(inst_ok);
    lemma_reads_ctl(p, v, cfg, st, f);
    lemma_vm_ctl(p, l, v, mem, cfg, st, f);
    let f1 = (f - 1) as nat;
    if p.insts@[k] is Callout {
        // A callout point (BT-callout-nop, #1831): no words, on to the
        // next head at the same position, as a `Jump` to it.
        let n2 = moved(cfg, k + 1, pos);
        lemma_charges_co(p, l, k);
        lemma_moved_vars(c.blk, l, cfg, k + 1, pos);
        assert(exec_b(is, c, mem, 0) == Some(c));
        assert(c.m.pc == l.heads[k + 1]);
        assert(at_head(c, mem, p, l, v, n2, st, f1));
        return Way { j: 0, e: c, nx: Nx::Head(n2, st, f1) };
    }
    if let Inst::Jump(t) = p.insts@[k] {
        let n2 = moved(cfg, t as int, pos);
        lemma_moved_vars(c.blk, l, cfg, t as int, pos);
        assert(goes_to(p.insts@[k], k, t as int));
        if t as int != k + 1 {
            lemma_at(is, q, body_insns(p, l, k, q), 0);
            lemma_s_b(is, c, mem, l.heads[t as int]);
            let e = exec_b(is, c, mem, 1)->0;
            assert(at_head(e, mem, p, l, v, n2, st, f1));
            Way { j: 1, e, nx: Nx::Head(n2, st, f1) }
        } else {
            assert(exec_b(is, c, mem, 0) == Some(c));
            assert(c.m.pc == l.heads[k + 1]);
            assert(at_head(c, mem, p, l, v, n2, st, f1));
            Way { j: 0, e: c, nx: Nx::Head(n2, st, f1) }
        }
    } else {
        lemma_at(is, q, body_insns(p, l, k, q), 0);
        lemma_s_b(is, c, mem, l.back);
        let e = exec_b(is, c, mem, 1)->0;
        assert(at_back(e, mem, p, l, v, st, f1));
        Way { j: 1, e, nx: Nx::Back(st, f1) }
    }
}

/// A head's template steps as `vm_run_c` does: its charge, then its body
/// by its kind. A `RepeatOne` is [`reps_sim`]'s; a `Jump` to the next
/// head inside a block takes no step and is [`lemma_run`]'s.
pub(crate) proof fn lemma_head_step(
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
        at_head(c, mem, p, l, v, cfg, st, f),
        !(p.insts@[cfg.pc] is RepeatOne),
        !(p.insts@[cfg.pc] matches Inst::Jump(t) && t == cfg.pc + 1 && l.chg[cfg.pc] == 0),
        !(p.insts@[cfg.pc] is Callout && l.chg[cfg.pc] == 0),
        // The backreferences' steps need the whole view (BT-view), which
        // every layout but one that narrows it is at; BT-scs takes only
        // the templates that keep x1 here (`btscs::lemma_scs_head_ord`).
        !l.scs ==> v.whole == v.s,
        l.scs ==> super::btscs::x1_tmpl(p.insts@[cfg.pc]) || super::btscs::x1_look(p, cfg.pc) || super::btscs::x1_grp(
            p,
            l,
            cfg.pc,
        ),
    ensures
        way_ok(is, mem, p, l, v, c, w, run_t(p, l, v, mem, cfg, st, f)),
        l.bail ==> way_reads(p, v, w, reads_ascii(p, v, cfg, st, f)),
        // BT-scs: the templates an scs body may hold keep x1 up to the
        // landing (main's (A)).
        super::btscs::x1_tmpl(p.insts@[cfg.pc]) || super::btscs::x1_look(p, cfg.pc) ==> super::btscs::x1_kept(is, c, mem,
            w.j),
        super::btscs::x1_grp(p, l, cfg.pc) ==> super::btscs::x1_kept(is, c, mem, w.j),
{
    let k = cfg.pc;
    let t = run_t(p, l, v, mem, cfg, st, f);
    lemma_heads_ge(is, p, l, k);
    lemma_charges(p, l, k);
    let (j0, c1) = lemma_head_charge(is, mem, p, l, v, c, cfg, st, f);
    if c1.m.pc == bail_pc() {
        assert(l.chg[k] > 0);
        return Way { j: j0, e: c1, nx: Nx::Bail };
    }
    assert(inst_ok(p, l, k));
    let w1 = match p.insts@[k] {
        Inst::Split { .. } => lemma_body_split(is, mem, p, l, v, c1, cfg, st, f),
        Inst::Jump(_) | Inst::Fail | Inst::Callout(_) => {
            let w = lemma_body_jf(is, mem, p, l, v, c1, cfg, st, f);
            if w.j == 0 {
                assert(l.chg[k] > 0);
            }
            w
        },
        Inst::Match => lemma_body_match(is, mem, p, l, v, c1, cfg, st, f),
        Inst::SetStart | Inst::Save(_) | Inst::Capture { .. } | Inst::RegSavePos { .. } | Inst::RegSet { .. } => {
            lemma_body_state(is, mem, p, l, v, c1, cfg, st, f)
        },
        Inst::Backref { .. } => {
            reveal(inst_ok);
            if let Inst::Backref { caseless: true, .. } = p.insts@[k] {
                // A caseless one (BT-ref-i), with the bail class's check in
                // a UTF program's code (BT-ref-iU).
                super::btrefi::lemma_body_refi(is, mem, p, l, v, c1, cfg, st, f)
            } else {
                super::btref::lemma_body_ref(is, mem, p, l, v, c1, cfg, st, f)
            }
        },
        // A case-sensitive duplicate-name reference (BT-reflist).
        Inst::BackrefList { .. } => {
            reveal(inst_ok);
            if let Inst::BackrefList { caseless: true, .. } = p.insts@[k] {
                // A caseless one (BT-reflist-i).
                super::btreflisti::lemma_body_reflisti(is, mem, p, l, v, c1, cfg, st, f)
            } else {
                super::btref::lemma_body_reflist(is, mem, p, l, v, c1, cfg, st, f)
            }
        },
        Inst::Assert(_) | Inst::WordBoundary { .. } => {
            reveal(inst_ok);
            super::btanchor::lemma_body_look(is, mem, p, l, v, c1, cfg, st, f)
        },
        Inst::LookStart { .. } | Inst::LookEnd => if super::btsim::look1_part(p, k) {
            super::btlook::lemma_look_step(is, mem, p, l, v, c1, cfg, st, f)
        } else if super::btnapl::own_n(p, l, k) {
            // A non-atomic lookaround's start or end (BT-napl), whose
            // steps keep the read set with the bail class (BT-vlb-u,
            // BT-napl-u).
            reveal(inst_ok);
            super::btnapl::lemma_napl_step(is, mem, p, l, v, c1, cfg, st, f)
        } else {
            // A lookaround the state model runs as a group (BT-group), its
            // reads those of where it goes (BT-lbu).
            reveal(inst_ok);
            super::btgroup::lemma_group_step(is, mem, p, l, v, c1, cfg, st, f)
        },
        Inst::Verb { .. } => {
            // A verb (BT-verbs) or an `(*ACCEPT)` (BT-accept), of a layout
            // with verbs; with the bail class (`btsim::bail_nv`) an
            // unnamed verb (BT-verbs-u) or an `(*ACCEPT)` (BT-accept-u;
            // beside recursion too, S2), its step reading no unit.
            reveal(inst_ok);
            reveal(super::btsim::bail_nv);
            if crate::vm::spec::accept_at(p, k) {
                let w = super::btaccept::lemma_accept_step(is, mem, p, l, v, c1, cfg, st, f);
                if l.bail && !(w.nx is Bail || w.nx is B3) {
                    super::btutf::lemma_reads_accept(p, v, cfg, st, f);
                }
                w
            } else {
                let w = super::btverb::lemma_verb_step(is, mem, p, l, v, c1, cfg, st, f);
                if l.bail && !(w.nx is Bail) {
                    if crate::vm::spec::verb_kind(p, k) is Some {
                        assert(super::btsim::verb_ok(p, l, k));
                        super::btutf::lemma_reads_verb(p, v, cfg, st, f);
                    } else {
                        // BT-verbs-mu: a mark-setting verb or a
                        // `(*SKIP:NAME)`, with the mark set.
                        super::btutf::lemma_reads_verb_m(p, v, cfg, st, f);
                    }
                }
                w
            }
        },
        Inst::AtomicStart | Inst::AtomicEnd => {
            reveal(inst_ok);
            if super::btnapl::own_n(p, l, k) {
                // BT-napl, with the bail class too (BT-napl-u).
                super::btnapl::lemma_napl_step(is, mem, p, l, v, c1, cfg, st, f)
            } else {
                // An atomic group (BT-group), with the bail class in UTF
                // mode too (BT-atomic-u): its reads those of where it goes.
                super::btgroup::lemma_group_step(is, mem, p, l, v, c1, cfg, st, f)
            }
        },
        // A condition on the capture state (BT-cond), of a layout with
        // verbs: no bail class.
        Inst::Cond { .. } => super::btcond::lemma_body_cond(is, mem, p, l, v, c1, cfg, st, f),
        // A script run's check (BT-sr), of a layout with verbs: no bail
        // class.
        Inst::ScriptRun { .. } => super::btsr::lemma_body_sr(is, mem, p, l, v, c1, cfg, st, f),
        // A counted group's test or an empty-iteration check (BT-count),
        // of a layout with verbs: no bail class.
        Inst::Repeat { .. } | Inst::NullCheck { .. } => super::btcount::lemma_body_count(
            is,
            mem,
            p,
            l,
            v,
            c1,
            cfg,
            st,
            f,
        ),
        // A count's increment (BT-count).
        Inst::RegIncr { .. } => super::btcount::lemma_body_incr(is, mem, p, l, v, c1, cfg, st, f),
        // A call and a called group's end (BT-recurse), of a layout with
        // verbs, with the bail class too (BT-u-rec): neither reads a unit.
        Inst::Recurse { .. } => {
            reveal(inst_ok);
            super::btrecrun::lemma_call_step(is, mem, p, l, v, c1, cfg, st, f)
        },
        Inst::GroupEnd { .. } => {
            reveal(inst_ok);
            assert(super::btsim::marks_ok(p, l));
            super::btrecrun::lemma_end_step(is, mem, p, l, v, c1, cfg, st, f)
        },
        // A lone `\R` (BT-R).
        Inst::AnyNewline => super::btnl::lemma_body_nl(is, mem, p, l, v, c1, cfg, st, f),
        // The native view's `LiteralAlt` (BT-wide).
        Inst::LiteralAlt { .. } => super::btwide::lemma_body_lalt(is, mem, p, l, v, c1, cfg, st, f),
        Inst::BackrefWide { .. } => super::btrefw::lemma_body_refw(is, mem, p, l, v, c1, cfg, st, f),
        // The native view's `AnyWide` (BT-wany).
        Inst::AnyWide { .. } => super::btwany::lemma_body_wany(is, mem, p, l, v, c1, cfg, st, f),
        // The native view's `NlWide` (BT-R-utf).
        Inst::NlWide => super::btnlu::lemma_body_nlw(is, mem, p, l, v, c1, cfg, st, f),
        Inst::PropWide { .. } => super::btpropw::lemma_body_pw(is, mem, p, l, v, c1, cfg, st, f),
        // A lone `\X` (BT-X).
        Inst::ExtGrapheme => super::btxg::lemma_body_xg(is, mem, p, l, v, c1, cfg, st, f),
        Inst::AnyNotNewline if super::btcrlf::crlf_at(p) => super::btcrlf::lemma_body_crlf(is, mem, p, l, v, c1, cfg, st, f),
        _ => {
            reveal(inst_ok);
            lemma_body_item(is, mem, p, l, v, c1, cfg, st, f)
        },
    };
    assert(lands_after(is, mem, p, l, v, c1, w1, t));
    assert(w1.j >= 1 || j0 >= 1);
    lemma_then(is, c, c1, w1.e, mem, j0, w1.j);
    if super::btscs::x1_tmpl(p.insts@[k]) || super::btscs::x1_look(p, k) || super::btscs::x1_grp(p, l, k) {
        super::btscs::lemma_x1_then(is, c, c1, mem, j0, w1.j);
    }
    Way { j: j0 + w1.j, ..w1 }
}

/// The routine's pop leaves what [`rel_core`] says of the stack without
/// its top. pub(crate) for BT-scs's restore frame (`btscs::lemma_scs_back_rs`).
pub(crate) proof fn lemma_core_pop(c: Bm, d: Bm, mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>, st: Seq<ChoiceC>)
    requires
        rel_core(c, mem, p, l, v, st),
        st.len() >= 1,
        d.fr == c.fr,
        d.blk == restore_blk(c.blk, c.fr, (st.len() - 1) * fw_l(l), 0, nv(l)),
        regs_ok(d.m),
        d.m.x[6] == mem.frames + 8 * ((st.len() - 1) * fw_l(l)),
        forall|r: int|
            0 <= r < 32 && r != 2 && r != 6 && r != 9 && r != 11 && r != 13 && r != 14 && r != 16 ==> #[trigger] d.m.x[r]
                == c.m.x[r],
    ensures
        rel_nl(d, mem, p, l, v, st.drop_last()),
        same_but_vars(d.blk, c.blk, l),
        // BT-link S2: a call's or a return's mark gives its word 2 back
        // as the link (its resume stores it), any other frame keeps the
        // block's.
        l.rec && st.last() is Rec ==> super::btlink::link_ok(
            c.fr[(st.len() - 1) * fw_l(l) + 2],
            d.fr,
            mem.frames,
            p,
            l,
            st.drop_last(),
        ),
        !(l.rec && st.last() is Rec) ==> rel_core(d, mem, p, l, v, st.drop_last()),
{
    let t = (st.len() - 1) * fw_l(l);
    lemma_fw(l, st.len() as int);
    lemma_stack_pop(c.fr, p, l, st);
    super::btscs::lemma_rs_inv_drop(l, st, v.whole.len() as int);
    assert(t + fw_l(l) <= c.fr.len());
    assert forall|j: int| 0 <= j < d.blk.len() implies 0 <= #[trigger] d.blk[j] < m64() by {
        if V0 <= j < V0 + nv(l) {
            assert(0 <= t + 4 + (j - V0) < c.fr.len());
        }
    }
    assert(same_but_vars(d.blk, c.blk, l));
    assert forall|j: int| 0 <= j < l.data.len() implies #[trigger] d.blk[super::btsim::d0(l) + j] == l.data[j] by {
        assert(c.blk[super::btsim::d0(l) + j] == l.data[j]);
    }
    if l.mark {
        lemma_blast_vars(c.blk, d.blk, l, mem.last);
    }
    if l.rec {
        let b = super::btsim::blink(l);
        super::btlink::lemma_link_pop(c.blk[b], c.fr, mem.frames, p, l, st);
        super::btlink::lemma_link_in(c, mem, p, l, v, st);
        assert(!(V0 <= b < V0 + nv(l)));
        assert(d.blk[b] == c.blk[b]);
    }
}

/// A `RepeatOne`'s choice point's frame on top: [`at_resume_rep`] past
/// the routine.
proof fn lemma_back_rep(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    d: Bm,
    st: Seq<ChoiceC>,
    f: nat,
)
    requires
        bt_code(is, p, l),
        rel_core(c, mem, p, l, v, st),
        rel_core(d, mem, p, l, v, st.drop_last()),
        st.len() >= 1,
        st.last() is Rep,
        // BT-vlb: no retry (`btvlb::lemma_back_retry`).
        st.last()->Rep_0.pc >= 0,
        w32(c.m.x[8]) <= f,
        frame_enc(c.fr, (st.len() - 1) * fw_l(l), p, l, st.last()),
        ({
            let t = (st.len() - 1) * fw_l(l);
            &&& d.m.pc == l.res[c.fr[t]]
            &&& c.fr[t + 1] <= c.m.x[1]
            &&& d.m.x[2] == c.fr[t + 1]
            &&& d.m.x[14] == c.fr[t + 2]
            &&& d.m.x[8] == c.m.x[8]
            &&& forall|j: int| 0 <= j < nv(l) ==> #[trigger] d.blk[V0 + j] == c.fr[t + 4 + j]
        }),
    ensures
        at_resume_rep(d, mem, p, l, v, st.drop_last(), snap(st.last()), st.last()->Rep_1, f),
{
    let t = (st.len() - 1) * fw_l(l);
    let s = c.fr[t];
    if let ChoiceC::Rep(y, aux) = st.last() {
        let k = l.sitek[s];
        assert(0 <= k < p.insts@.len() && l.site[k] == s);
        assert forall|j: int| 0 <= j < nv(l) implies #[trigger] d.blk[V0 + j] == var_word(l, y, j) by {
            assert(d.blk[V0 + j] == c.fr[t + 4 + j]);
        }
        lemma_words_enc(d.blk, l, y);
    }
}

/// The backtrack routine steps as `vm_back_c` does: no match with no
/// frame, else the top frame popped and on through its site's resume
/// template ([`reps_sim`]'s for a repeat's), or the bail exit.
pub(crate) proof fn lemma_back_step(
    is: Seq<Insn>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    st: Seq<ChoiceC>,
    f: nat,
) -> (w: Way)
    requires
        bt_code(is, p, l),
        reps_sim(is, mem, p, l, v),
        at_back(c, mem, p, l, v, st, f),
        // The next start needs the whole view (BT-view): at a narrowed
        // one, `lemma_run` takes `scs_sim`'s step instead.
        st.len() == 0 ==> v.whole == v.s,
        // BT-scs takes only a choice point's or a repeat's frame here
        // (`btscs::lemma_scs_back_ord`); no frame goes to the next
        // start's guard (`btscs::lemma_scs_back_empty`).
        l.scs ==> super::btscs::ord_top(p, st),
    ensures
        way_ok(is, mem, p, l, v, c, w, back_t(p, l, v, mem, st, f)),
        l.bail ==> way_reads(p, v, w, reads_back(p, v, st, f)),
        // BT-scs: a choice point's resume, and a repeat's but a `\R`
        // repeat's or a repeated literal's, keep x1 up to the landing
        // (main's (A)); so does the routine with no frame.
        st.len() == 0 || (st.len() >= 1 && (st.last() is At || (st.last() matches ChoiceC::Rep(y, _) && y.pc >= 0
            && !(p.insts@[y.pc + 1] is AnyNewline) && !(p.insts@[y.pc + 1] is NlWide) && !(p.insts@[y.pc + 1] is ExtGrapheme) && !(p.insts@[y.pc + 1] is Literal))))
            ==> super::btscs::x1_kept(
            is,
            c,
            mem,
            w.j,
        ),
{
    let fw = fw_l(l);
    let b = st.len() * fw;
    lemma_fw(l, st.len() as int);
    assert(8 * c.fr.len() >= 8 * b);
    assert forall|s: int| 0 <= s < nsites(l) implies super::btrun::place(#[trigger] l.res[s]) by {
        assert(0 <= l.sitek[s] < p.insts@.len());
    }
    let (j, d) = lemma_back(is, c, mem, l, b);
    lemma_reads_back(p, v, st, f);
    if st.len() == 0 {
        assert(d.m.pc == next_pc(l));
        assert(st =~= Seq::<ChoiceC>::empty());
        lemma_vm_back_none(p, l, v, mem, f);
        assert(d.m.x[1] == c.m.x[1] && d.m.x[4] == c.m.x[4] && d.m.x[6] == c.m.x[6] && d.m.x[7] == c.m.x[7]
            && d.m.x[8] == c.m.x[8]);
        assert(at_next(d, mem, p, l, v));
        return Way { j, e: d, nx: Nx::Next };
    }
    if d.m.pc == bail_pc() {
        return Way { j, e: d, nx: Nx::Bail };
    }
    let t = b - fw;
    assert(t == (st.len() - 1) * fw);
    lemma_stack_pop(c.fr, p, l, st);
    let s = c.fr[t];
    vstd::arithmetic::div_mod::lemma_small_mod(s as nat, 0x1_0000_0000nat);
    let k = l.sitek[s];
    assert(0 <= k < p.insts@.len() && l.site[k] == s && at_code(is, l.res[s], resume_insns(p, l, k)));
    lemma_core_pop(c, d, mem, p, l, v, st);
    let rest = st.drop_last();
    let top = st.last();
    assert forall|jv: int| 0 <= jv < nv(l) implies #[trigger] d.blk[V0 + jv] == c.fr[t + 4 + jv] by {}
    lemma_charges(p, l, k);
    match top {
        ChoiceC::At(y) => {
            reveal(resume_insns);
            assert(inst_ok(p, l, k));
            reveal(inst_ok);
            super::btscs::lemma_x1_more(is, c, mem, j, d);
            if let Inst::Split { first, second } = p.insts@[k] {
                lemma_at(is, l.res[s], resume_insns(p, l, k), 0);
                lemma_s_b(is, d, mem, l.heads[second as int]);
                let e = exec_b(is, d, mem, 1)->0;
                lemma_then(is, c, d, e, mem, j, 1);
                assert(goes_to(p.insts@[k], k, second as int));
                assert forall|jv: int| 0 <= jv < nv(l) implies #[trigger] e.blk[V0 + jv] == var_word(l, y, jv) by {
                    assert(e.blk[V0 + jv] == c.fr[t + 4 + jv]);
                }
                lemma_words_enc(e.blk, l, y);
                assert(at_head(e, mem, p, l, v, y, rest, f));
                crate::vm::spec_csm::lemma_back_csm_at(p, l.ctx, v, mem.last, st, f);
                Way { j: j + 1, e, nx: Nx::Head(y, rest, f) }
            } else if p.insts@[k] is Repeat {
                // A counted group's test's choice point (BT-count): on at
                // its other way's head.
                let t2 = super::btsim::count_res(p.insts@[k], k);
                assert(y.pc == t2);
                super::btcount::lemma_count_lay(is, p, l, k);
                super::btcount::lemma_count_heads(p, l, k);
                assert(0 <= t2 < p.insts@.len() && l.chg[t2] > 0);
                lemma_at(is, l.res[s], resume_insns(p, l, k), 0);
                lemma_s_b(is, d, mem, l.heads[t2]);
                let e = exec_b(is, d, mem, 1)->0;
                lemma_then(is, c, d, e, mem, j, 1);
                assert forall|jv: int| 0 <= jv < nv(l) implies #[trigger] e.blk[V0 + jv] == var_word(l, y, jv) by {
                    assert(e.blk[V0 + jv] == c.fr[t + 4 + jv]);
                }
                lemma_words_enc(e.blk, l, y);
                assert(at_head(e, mem, p, l, v, y, rest, f));
                crate::vm::spec_csm::lemma_back_csm_at(p, l.ctx, v, mem.last, st, f);
                Way { j: j + 1, e, nx: Nx::Head(y, rest, f) }
            } else {
                Way { j, e: d, nx: Nx::Bail }
            }
        },
        ChoiceC::Rep(y, aux) => {
            // BT-vlb: a variable-length lookbehind's retry.
            if y.pc < 0 {
                let w2 = super::btvlb::lemma_back_retry(is, mem, p, l, v, c, d, st, f);
                return lemma_way_after(is, mem, p, l, v, c, d, j, w2, back_t(p, l, v, mem, st, f));
            }
            lemma_back_rep(is, mem, p, l, v, c, d, st, f);
            assert(rest.push(top) =~= st);
            assert(at_resume_rep(d, mem, p, l, v, rest, y, aux, f));
            assert(leads(
                is,
                mem,
                p,
                l,
                v,
                d,
                back_t(p, l, v, mem, rest.push(ChoiceC::Rep(y, aux)), f),
                reads_back(p, v, rest.push(ChoiceC::Rep(y, aux)), f),
            ));
            if !(p.insts@[y.pc + 1] is AnyNewline) && !(p.insts@[y.pc + 1] is NlWide) && !(p.insts@[y.pc + 1] is ExtGrapheme) && !(p.insts@[y.pc + 1] is Literal) {
                // BT-scs: the repeat's resume keeps x1 (`btscs::reps_x1`).
                super::btrep::lemma_reps_x1(is, mem, p, l, v);
                assert(at_resume_rep(d, mem, p, l, v, rest, y, aux, f));
                let w2 = choose|w2: Way|
                    #[trigger] way_ok(is, mem, p, l, v, d, w2, back_t(p, l, v, mem, st, f)) && (l.bail ==> way_reads(
                        p,
                        v,
                        w2,
                        reads_back(p, v, st, f),
                    )) && super::btscs::x1_kept(is, d, mem, w2.j);
                super::btscs::lemma_x1_then(is, c, d, mem, j, w2.j);
                return lemma_way_after(is, mem, p, l, v, c, d, j, w2, back_t(p, l, v, mem, st, f));
            }
            let w2 = choose|w2: Way|
                #[trigger] way_ok(is, mem, p, l, v, d, w2, back_t(p, l, v, mem, st, f)) && (l.bail ==> way_reads(
                    p,
                    v,
                    w2,
                    reads_back(p, v, st, f),
                ));
            lemma_way_after(is, mem, p, l, v, c, d, j, w2, back_t(p, l, v, mem, st, f))
        },
        // A group's mark (BT-group): its resume template.
        ChoiceC::Mark(y, kind) => {
            assert(inst_ok(p, l, k));
            reveal(inst_ok);
            assert(forall|jv: int| 0 <= jv < nv(l) ==> #[trigger] d.blk[V0 + jv] == var_word(l, y, jv));
            lemma_words_enc(d.blk, l, y);
            assert(rest.push(top) =~= st);
            // BT-napl: a closed frame or a non-atomic lookaround's mark.
            let w2 = if super::btnapl::closed_fr(l, top) || super::btnapl::napl_at(p, l, y.pc) {
                super::btnapl::lemma_napl_resume(is, mem, p, l, v, d, rest, top, c.fr, t, f)
            } else if super::btscs::scs_mark(p, l, y.pc) {
                // BT-scs: a scan_substring's mark.
                super::btscs::lemma_scs_mark_resume(is, mem, p, l, v, d, rest, y, kind, f)
            } else {
                super::btgroup::lemma_mark_resume(is, mem, p, l, v, d, rest, y, kind, f)
            };
            lemma_way_after(is, mem, p, l, v, c, d, j, w2, back_t(p, l, v, mem, st, f))
        },
        // A verb's choice point (BT-verbs): its resume template. With the
        // bail class (BT-verbs-u) the reads of where it lands give those
        // of backtracking onto it (`btutf::lemma_reads_vback`, at the
        // layout's context map: the template cuts at the static
        // boundary, S2b).
        ChoiceC::Verb(y) => {
            assert(inst_ok(p, l, k));
            reveal(inst_ok);
            assert(forall|jv: int| 0 <= jv < nv(l) ==> #[trigger] d.blk[V0 + jv] == var_word(l, y, jv));
            lemma_words_enc(d.blk, l, y);
            assert(rest.push(top) =~= st);
            if crate::vm::spec::skip_named(p, y.pc) is Some {
                // BT-skipname: a `(*SKIP:NAME)`'s. With the bail class
                // (BT-verbs-mu, `btsim::mark_lay`: no lookaround) its
                // search ends the attempt or goes on below it, as the read
                // set says (`btutf_mark::lemma_reads_skipn_back`).
                let w2 = super::btskipn::lemma_skipn_resume(is, mem, p, l, v, d, rest, y, f);
                if l.bail && !(w2.nx is Bail) && nx_reads(p, v, w2.nx) {
                    assert(l.mark);
                    assert(super::btsim::mark_lay(p, l));
                    super::btutf_mark::lemma_mark_lay_u(p);
                    if f >= 1 {
                        // A search that finds nothing: with a site to scan
                        // for the code bailed, and with none it went on
                        // below the choice point, reading there. Beside
                        // recursion (BT-verbs-mur, #2463), where the search
                        // takes it (`btskipn::skipr_nx`).
                        if !crate::vm::spec::no_recurse(p) {
                            assert(super::btskipn::skipr_nx(p, rest, crate::vm::spec::skip_named(p, y.pc)->0, w2.nx, f));
                        } else if crate::vm::spec::skip_search(p, rest, crate::vm::spec::skip_named(p, y.pc)->0) is NotFound {
                            assert(super::btskipn::skipn_sites(p, l, y.pc).len() == 0);
                            assert(w2.nx == Nx::Back(rest, (f - 1) as nat));
                        }
                        super::btutf_mark::lemma_reads_skipn_back(p, v, rest, y, f);
                    } else {
                        // No fuel: the read set holds.
                        reveal_with_fuel(super::btutf::reads_back, 1);
                    }
                }
                return lemma_way_after(is, mem, p, l, v, c, d, j, w2, back_t(p, l, v, mem, st, f));
            }
            let w2 = super::btverb::lemma_verb_resume(is, mem, p, l, v, d, rest, y, f);
            if l.bail && !(w2.nx is Bail) && nx_reads(p, v, w2.nx) {
                reveal(super::btsim::bail_nv);
                assert(super::btsim::bt_code_u(is, p, l));
                if crate::vm::spec::verb_kind(p, y.pc) is Some {
                    assert(super::btsim::verb_ok(p, l, k));
                    assert(!crate::vm::spec::no_verb(p));
                    super::btutf::lemma_reads_vback(p, l.ctx, v, rest, y, f);
                } else {
                    // BT-verbs-mu: a mark-setting verb's.
                    super::btutf::lemma_reads_vback_m(p, l.ctx, v, rest, y, f);
                }
            }
            lemma_way_after(is, mem, p, l, v, c, d, j, w2, back_t(p, l, v, mem, st, f))
        },
        // A call's or a return's mark (BT-recurse): its resume template,
        // with the bail class too (BT-u-rec).
        ChoiceC::Rec(y) => {
            assert(inst_ok(p, l, k));
            reveal(inst_ok);
            assert(rest.push(top) =~= st);
            let w2 = super::btrecrun::lemma_rec_resume(is, mem, p, l, v, d, rest, y, f);
            lemma_way_after(is, mem, p, l, v, c, d, j, w2, back_t(p, l, v, mem, st, f))
        },
    }
}

// ---- The run ----

/// [`lemma_run`]'s second measure: a head inside a block, which may take
/// no step, before the next one.
pub(crate) open spec fn nx_rank(l: BtLay, nx: Nx) -> nat {
    match nx {
        Nx::Head(cfg, _, _) => if l.chg[cfg.pc] == 0 {
            1
        } else {
            0
        },
        _ => 0,
    }
}

/// From the bail exit a return reports status 2.
pub(crate) proof fn lemma_bail_ret(is: Seq<Insn>, l: BtLay, e: Bm, mem: BMem, m: nat, d: Bm)
    requires
        at_code(is, 0, prologue_insns(l)),
        e.m.pc == bail_pc(),
        exec_b(is, e, mem, m) == Some(d),
        regs_ok(e.m),
        fin(is, d),
    ensures
        d.m.x[0] == 2,
{
    lemma_at(is, 0, prologue_insns(l), 4);
    lemma_at(is, 0, prologue_insns(l), 5);
    if m == 0 {
        assert(exec_b(is, e, mem, 0) == Some(e));
    } else {
        lemma_s(is, e, mem, Insn::Movz { t: 0, imm: 2 });
        let e1 = exec_b(is, e, mem, 1)->0;
        assert(fin(is, e1) && e1.m.x[0] == 2);
        lemma_det(is, e, mem, m, d, 1, e1);
    }
}

/// From the no-match exit a return reports status 0, the block as it was
/// (a verb's end, BT-verbs).
proof fn lemma_vend_ret(is: Seq<Insn>, l: BtLay, e: Bm, mem: BMem, m: nat, d: Bm)
    requires
        at_code(is, 0, prologue_insns(l)),
        e.m.pc == nomatch_pc(),
        exec_b(is, e, mem, m) == Some(d),
        regs_ok(e.m),
        fin(is, d),
    ensures
        d.m.x[0] == 0,
        d.blk == e.blk,
{
    lemma_at(is, 0, prologue_insns(l), 2);
    lemma_at(is, 0, prologue_insns(l), 3);
    if m == 0 {
        assert(exec_b(is, e, mem, 0) == Some(e));
    } else {
        lemma_s(is, e, mem, Insn::Movz { t: 0, imm: 0 });
        let e1 = exec_b(is, e, mem, 1)->0;
        assert(fin(is, e1) && e1.m.x[0] == 0);
        lemma_det(is, e, mem, m, d, 1, e1);
    }
}

/// From the bail class's exit a return reports status 3, the block as it
/// was.
proof fn lemma_b3_ret(is: Seq<Insn>, l: BtLay, e: Bm, mem: BMem, m: nat, d: Bm)
    requires
        at_code(is, 0, prologue_insns(l)),
        e.m.pc == b3_pc(),
        exec_b(is, e, mem, m) == Some(d),
        regs_ok(e.m),
        fin(is, d),
    ensures
        d.m.x[0] == 3,
        d.blk == e.blk,
{
    lemma_at(is, 0, prologue_insns(l), 6);
    lemma_at(is, 0, prologue_insns(l), 7);
    if m == 0 {
        assert(exec_b(is, e, mem, 0) == Some(e));
    } else {
        lemma_s(is, e, mem, Insn::Movz { t: 0, imm: 3 });
        let e1 = exec_b(is, e, mem, 1)->0;
        assert(fin(is, e1) && e1.m.x[0] == 3);
        lemma_det(is, e, mem, m, d, 1, e1);
    }
}

/// The run of the code from a state of the relation, to a return `d` in
/// `k` steps. Answering `false`: a bail (status 2), or the bail class's
/// (status 3) with the attempt's start still in `B_AT`. Answering `true`:
/// a match the VM term the state stands for answers, with the attempt's
/// start still in `B_AT`, or the next start reached on the way, the term
/// answering no match; and then, with the bail class, the term's reads
/// are below 0x80 ([`nx_reads`]).
///
/// BT-view: the run is over the window memory `wm` of the attempt at the
/// whole view `v0`; the relation's state is at the view `v` in force, over
/// its memory `mem` ([`vmem`]), which only a layout that narrows the view
/// (`l.scs`) changes, at a [`Nx::HeadV`] or [`Nx::BackV`] landing. There
/// [`scs_sim`], over the states the attempt's run from `c0` reaches (`c`
/// is `i0` steps on), gives each step of such a layout, over its view's
/// memory and over the window alike, and puts the next start at `v0`.
#[verifier::spinoff_prover]
proof fn lemma_run(
    is: Seq<Insn>,
    wm: BMem,
    c0: Bm,
    i0: nat,
    v0: AttemptView<u8>,
    mem: BMem,
    p: Program<u8>,
    l: BtLay,
    v: AttemptView<u8>,
    c: Bm,
    nx: Nx,
    t: BtT,
    k: nat,
    d: Bm,
) -> (ok: bool)
    requires
        bt_code(is, p, l),
        reps_all(is, wm, p, l),
        mem == vmem(wm, v),
        wm.subj == v0.whole,
        v0.whole == v0.s,
        v.whole == v0.whole,
        !l.scs ==> v == v0,
        l.scs ==> scs_sim(is, wm, c0, v0, p, l),
        l.scs ==> exec_b(is, c0, wm, i0) == Some(c),
        nx is Head || nx is Back,
        lands(is, mem, p, l, v, c, nx, t),
        exec_b(is, c, wm, k) == Some(d),
        fin(is, d),
    ensures
        !ok ==> d.m.x[0] == 2 || (d.m.x[0] == 3 && d.blk[B_AT as int] == wm.at),
        ok ==> ran_ret(d, l, t, wm.at) || ran_verb(d, l, t) || (crate::vm::spec::ended_of(t) == Some(Ended::NoMatch)
            && exists|j: nat, e: Bm, x: int|
            #![trigger exec_b(is, c, wm, j), at_next(e, mlast(wm, x), p, l, v0)]
            j < k && exec_b(is, c, wm, j) == Some(e) && at_next(e, mlast(wm, x), p, l, v0) && exec_b(
                is,
                e,
                wm,
                (k - j) as nat,
            ) == Some(d) && (l.mark ==> t == nomatch_t(mlast(wm, x)))),
        ok && l.bail ==> nx_reads(p, v, nx),
    decreases k, nx_rank(l, nx),
{
    reveal(lands_view);
    reveal(lands_m);
    let w = match nx {
        Nx::Head(cfg, st, f) => {
            let pc = cfg.pc;
            if p.insts@[pc] matches Inst::Jump(tt) && tt == pc + 1 && l.chg[pc] == 0 {
                // No step: the template is empty.
                lemma_body_code(is, p, l, pc);
                lemma_charges(p, l, pc);
                assert(goes_to(p.insts@[pc], pc, pc + 1));
                assert(pc + 1 < p.insts@.len());
                lemma_vm_ctl(p, l, v, mem, cfg, st, f);
                lemma_reads_ctl(p, v, cfg, st, f);
                let n2 = moved(cfg, pc + 1, cfg.pos);
                lemma_moved_vars(c.blk, l, cfg, pc + 1, cfg.pos);
                let f1 = (f - 1) as nat;
                assert(at_head(c, mem, p, l, v, n2, st, f1));
                return lemma_run(is, wm, c0, i0, v0, mem, p, l, v, c, Nx::Head(n2, st, f1), t, k, d);
            }
            if p.insts@[pc] is Callout && l.chg[pc] == 0 {
                // A callout point inside a block (BT-callout-nop, #1831):
                // no step, the template is empty, as a `Jump` to the next
                // head's; the next head charges, as it follows one not
                // straight.
                lemma_body_code(is, p, l, pc);
                lemma_charges(p, l, pc);
                assert(inst_ok(p, l, pc));
                reveal(inst_ok);
                assert(pc + 1 < p.insts@.len());
                lemma_charges_co(p, l, pc);
                lemma_vm_ctl(p, l, v, mem, cfg, st, f);
                // Its reads are the next head's (BT-callout-u).
                lemma_reads_ctl(p, v, cfg, st, f);
                let n2 = moved(cfg, pc + 1, cfg.pos);
                lemma_moved_vars(c.blk, l, cfg, pc + 1, cfg.pos);
                let f1 = (f - 1) as nat;
                assert(at_head(c, mem, p, l, v, n2, st, f1));
                return lemma_run(is, wm, c0, i0, v0, mem, p, l, v, c, Nx::Head(n2, st, f1), t, k, d);
            }
            if l.scs {
                // A layout that narrows the view: `scs_sim`'s step, over
                // the window too.
                lemma_scs_head(is, wm, c0, v0, p, l, i0, c, v, cfg, st, f)
            } else if p.insts@[pc] is RepeatOne {
                assert(at_head(c, mem, p, l, v, cfg, st, f));
                assert(reps_sim(is, mlast(vmem(wm, v), wm.last), p, l, v));
                assert(mlast(vmem(wm, v), wm.last) == vmem(wm, v));
                choose|w: Way|
                    #[trigger] way_ok(is, mem, p, l, v, c, w, t) && (l.bail ==> way_reads(
                        p,
                        v,
                        w,
                        reads_ascii(p, v, cfg, st, f),
                    ))
            } else {
                lemma_head_step(is, mem, p, l, v, c, cfg, st, f)
            }
        },
        Nx::Back(st, f) => {
            if l.scs {
                // A layout that narrows the view: `scs_sim`'s step, over
                // the window too.
                lemma_scs_back(is, wm, c0, v0, p, l, i0, c, v, st, f)
            } else {
                assert(reps_sim(is, mlast(vmem(wm, v), wm.last), p, l, v));
                assert(mlast(vmem(wm, v), wm.last) == mem);
                lemma_back_step(is, mem, p, l, v, c, st, f)
            }
        },
        _ => {
            return false;
        },
    };
    assert(l.bail ==> way_reads(p, v, w, nx_reads(p, v, nx)));
    // The step over the window: the view's memory is the window's at a
    // whole view, else `scs_sim`'s step was over the window too.
    if v.whole == v.s {
        assert(mem == wm);
    }
    assert(exec_b(is, c, wm, w.j) == Some(w.e));
    lemma_det(is, c, wm, w.j, w.e, k, d);
    let m = (k - w.j) as nat;
    // The landing is on the attempt's run, `i0 + w.j` steps on.
    let i1 = i0 + w.j;
    if l.scs {
        lemma_then(is, c0, c, w.e, wm, i0, w.j);
    }
    match w.nx {
        Nx::Ret => {
            if m >= 1 {
                lemma_fin_stops(is, w.e, wm, m);
            }
            assert(exec_b(is, w.e, wm, 0) == Some(w.e));
            true
        },
        Nx::Bail => {
            lemma_bail_ret(is, l, w.e, wm, m, d);
            false
        },
        Nx::B3 => {
            lemma_b3_ret(is, l, w.e, wm, m, d);
            false
        },
        Nx::Verb => {
            // A verb ended the attempt (BT-verbs): status 0, its outcome in
            // the block.
            lemma_vend_ret(is, l, w.e, wm, m, d);
            if l.mark {
                // BT-mark part 3: the marks are `B_LAST`'s, which the
                // return keeps.
                reveal(verb_marks);
            }
            true
        },
        Nx::Next => {
            assert(at_next(w.e, vmem(wm, v), p, l, v));
            if v != v0 {
                // The next start at a view other than the attempt's, a
                // whole one: `scs_sim` puts it at `v0`.
                lemma_scs_next(is, wm, c0, v0, p, l, i1, w.e, v);
            } else {
                assert(mem == wm);
            }
            // The next start is no return: the run goes on past it.
            lemma_next_code(is, p, l);
            if m == 0 {
                assert(exec_b(is, w.e, wm, 0) == Some(w.e));
                assert(is[next_pc(l)] == (Insn::LdrBlk { t: 11, k: B_AT }));
            }
            assert(exec_b(is, c, wm, w.j) == Some(w.e));
            assert(mlast(wm, wm.last) == wm);
            // BT-mark part 3: the term answers no match with the window's
            // last mark (a layout with the mark's words keeps the view).
            assert(l.mark ==> t == nomatch_t(mlast(wm, wm.last)));
            true
        },
        Nx::HeadM(x, cfg, st, f) => {
            // A mark-setting verb set the last mark `x` (BT-mark part 3):
            // the run goes on over the window memory with it, which runs
            // alike (`btsim::lemma_exec_b_mem`).
            let wm2 = mlast(wm, x);
            assert(mlast(mem, x) == vmem(wm2, v));
            assert(!l.scs);
            lemma_exec_b_mem(is, w.e, wm, wm2, m);
            assert forall|w3: AttemptView<u8>, y: int| #[trigger] reps_sim(is, mlast(vmem(wm2, w3), y), p, l, w3) by {
                assert(mlast(vmem(wm2, w3), y) == mlast(vmem(wm, w3), y));
            }
            let ok = lemma_run(is, wm2, c0, i1, v0, mlast(mem, x), p, l, v, w.e, Nx::Head(cfg, st, f), t, m, d);
            if ok && !ran_ret(d, l, t, wm.at) && !ran_verb(d, l, t) {
                let (j2, e2, y) = choose|j2: nat, e2: Bm, y: int|
                    #![trigger exec_b(is, w.e, wm2, j2), at_next(e2, mlast(wm2, y), p, l, v0)]
                    j2 < m && exec_b(is, w.e, wm2, j2) == Some(e2) && at_next(e2, mlast(wm2, y), p, l, v0) && exec_b(
                        is,
                        e2,
                        wm2,
                        (m - j2) as nat,
                    ) == Some(d) && (l.mark ==> t == nomatch_t(mlast(wm2, y)));
                lemma_exec_b_mem(is, w.e, wm2, wm, j2);
                lemma_exec_b_mem(is, e2, wm2, wm, (m - j2) as nat);
                assert(mlast(wm2, y) == mlast(wm, y));
                lemma_then(is, c, w.e, e2, wm, w.j, j2);
                assert((k - (w.j + j2)) as nat == (m - j2) as nat);
                assert(exec_b(is, c, wm, w.j + j2) == Some(e2));
                assert(at_next(e2, mlast(wm, y), p, l, v0));
            }
            ok
        },
        _ => {
            // The run goes on from the landing, at the view it is at.
            let ok = match w.nx {
                Nx::HeadV(w2, cfg, st, f) => {
                    assert(vmem(mem, w2) == vmem(wm, w2));
                    lemma_run(is, wm, c0, i1, v0, vmem(wm, w2), p, l, w2, w.e, Nx::Head(cfg, st, f), t, m, d)
                },
                Nx::BackV(w2, st, f) => {
                    assert(vmem(mem, w2) == vmem(wm, w2));
                    lemma_run(is, wm, c0, i1, v0, vmem(wm, w2), p, l, w2, w.e, Nx::Back(st, f), t, m, d)
                },
                _ => lemma_run(is, wm, c0, i1, v0, mem, p, l, v, w.e, w.nx, t, m, d),
            };
            if ok && !ran_ret(d, l, t, wm.at) && !ran_verb(d, l, t) {
                let (j2, e2, y) = choose|j2: nat, e2: Bm, y: int|
                    #![trigger exec_b(is, w.e, wm, j2), at_next(e2, mlast(wm, y), p, l, v0)]
                    j2 < m && exec_b(is, w.e, wm, j2) == Some(e2) && at_next(e2, mlast(wm, y), p, l, v0) && exec_b(
                        is,
                        e2,
                        wm,
                        (m - j2) as nat,
                    ) == Some(d) && (l.mark ==> t == nomatch_t(mlast(wm, y)));
                lemma_then(is, c, w.e, e2, wm, w.j, j2);
                assert((k - (w.j + j2)) as nat == (m - j2) as nat);
                assert(exec_b(is, c, wm, w.j + j2) == Some(e2));
            }
            ok
        },
    }
}

/// The code holds the next start (BT-F) at [`next_pc`].
pub(crate) proof fn lemma_next_code(is: Seq<Insn>, p: Program<u8>, l: BtLay)
    requires
        bt_code(is, p, l),
    ensures
        at_code(is, next_pc(l), next_insns(next_pc(l), l)),
        is[next_pc(l)] == (Insn::LdrBlk { t: 11, k: B_AT }),
        0 <= next_pc(l) < is.len(),
{
    lemma_next_at(is, l);
    lemma_at(is, next_pc(l), next_insns(next_pc(l), l), 0);
}

// ---- The search (BT-F) ----

/// A start the skip of an ASCII-led program ([`super::btsim::ascii_led`])
/// steps over without its attempt reading below 0x80: one whose unit is at
/// or above 0x80. In UTF mode that attempt fails at its first unit test
/// (`btskip::lemma_led_rejects`).
pub(crate) open spec fn led_b(p: Program<u8>, v: AttemptView<u8>, r: int) -> bool {
    super::btsim::ascii_led(p) && 0 <= r < v.s.len() && v.s[r] >= 0x80
}

/// The attempt at `r` (`start_config`) answers no match within `n0`
/// calls; with `rd`, a run whose reads are below 0x80
/// ([`btutf::reads_ascii`](super::btutf::reads_ascii)), or a start
/// [`led_b`] holds of.
pub(crate) open spec fn fails_within(p: Program<u8>, v: AttemptView<u8>, r: int, n0: int, rd: bool, ctx: Seq<int>) -> bool {
    exists|n: nat|
        n <= n0 && #[trigger] vm_run_cs(p, ctx, v, start_config(p, r), Seq::<ChoiceC>::empty(), n) == Some(Ended::NoMatch) && (rd
            ==> reads_ascii(p, v, start_config(p, r), Seq::<ChoiceC>::empty(), n) || led_b(p, v, r))
}

/// The attempt at `r` answers the match `fd` within `n0` calls; with
/// `rd`, a run whose reads are below 0x80.
pub(crate) open spec fn finds_within(p: Program<u8>, v: AttemptView<u8>, r: int, n0: int, fd: Found, rd: bool, ctx: Seq<int>) -> bool {
    exists|n: nat|
        n <= n0 && #[trigger] vm_run_cs(p, ctx, v, start_config(p, r), Seq::<ChoiceC>::empty(), n) == Some(Ended::Match(fd)) && (rd
            ==> reads_ascii(p, v, start_config(p, r), Seq::<ChoiceC>::empty(), n))
}

/// The attempt at `r` ends with the verb's outcome `o` within `n0` calls
/// (BT-verbs).
pub(crate) open spec fn ends_within(p: Program<u8>, v: AttemptView<u8>, r: int, n0: int, rd: bool, ctx: Seq<int>, o: Ended) -> bool {
    exists|n: nat|
        n <= n0 && #[trigger] vm_run_cs(p, ctx, v, start_config(p, r), Seq::<ChoiceC>::empty(), n) == Some(o) && (rd
            ==> reads_ascii(p, v, start_config(p, r), Seq::<ChoiceC>::empty(), n))
}

/// A verb's outcome a status-0 return of a layout with verbs reports
/// ([`vanswer`]); none for any other layout.
pub(crate) open spec fn vans(l: BtLay, blk: Seq<int>) -> Option<Ended> {
    if l.verbs {
        vanswer(blk)
    } else {
        None
    }
}

/// What the search over the starts `a..=hi` answers with status `s`,
/// each attempt within `n0` calls (JF1's `lemma_find_leftmost`, for the
/// VM): 1, the leftmost start `q` whose attempt matches, with its match
/// `fd`, every start before it failing; 0 with no verb's outcome `vo`,
/// every start failing, and with one, a start whose attempt ended with it
/// (BT-verbs), every start before it failing; 3 (the bail class's), every
/// start before `q` failing, `q` not decided. With `rd` (the bail
/// class), each of those attempts' reads are below 0x80. The runs are
/// `vm_run_cs`'s over the context map `ctx` (BT-verbs).
pub(crate) open spec fn searched(
    p: Program<u8>,
    v: AttemptView<u8>,
    a: int,
    hi: int,
    n0: int,
    s: int,
    q: int,
    fd: Found,
    rd: bool,
    ctx: Seq<int>,
    vo: Option<Ended>,
) -> bool {
    &&& s == 1 ==> a <= q <= hi && (forall|r: int| a <= r < q ==> #[trigger] fails_within(p, v, r, n0, rd, ctx)) && finds_within(
        p,
        v,
        q,
        n0,
        fd,
        rd,
        ctx,
    )
    &&& s == 3 ==> a <= q <= hi && forall|r: int| a <= r < q ==> #[trigger] fails_within(p, v, r, n0, rd, ctx)
    &&& s == 0 && vo is None ==> forall|r: int| a <= r <= hi ==> #[trigger] fails_within(p, v, r, n0, rd, ctx)
    &&& s == 0 && vo is Some ==> exists|x: int|
        a <= x <= hi && (forall|r: int| a <= r < x ==> #[trigger] fails_within(p, v, r, n0, rd, ctx)) && #[trigger] ends_within(
            p,
            v,
            x,
            n0,
            rd,
            ctx,
            vo->0,
        )
}

/// The marks a return leaves in the block of a layout with the mark's
/// words (BT-mark part 3): the mark variable's and `B_LAST`'s.
pub(crate) open spec fn marks_of(blk: Seq<int>, l: BtLay) -> crate::vm::spec::MarkPair {
    crate::vm::spec::MarkPair { mark: dec_mark(blk[super::btsim::vmark(l)]), last: dec_mark(blk[blast(l)]) }
}

/// What the attempt at `a` answers with status `s` in the run with marks
/// (BT-mark part 3), within `n0` calls, from the last mark `last`
/// (`spec_csm::vm_run_csm`): 1, the match `fd` with the marks `mp`; 0,
/// the verb's outcome `vo` or, with none, no match, with no mark and
/// `mp`'s last mark. One attempt: a program with a mark-setting verb is
/// a verb program, whose search takes one start per call. Status 3
/// leaves the attempt undecided, and 2 is a bail. With `rd` (the bail
/// class, BT-verbs-mu), a run whose reads are below 0x80
/// (`btutf::reads_ascii`).
pub(crate) open spec fn searched_m(
    p: Program<u8>,
    v: AttemptView<u8>,
    a: int,
    n0: int,
    s: int,
    fd: Found,
    mp: crate::vm::spec::MarkPair,
    last: int,
    ctx: Seq<int>,
    vo: Option<Ended>,
    rd: bool,
) -> bool {
    &&& s == 1 ==> exists|n: nat|
        n <= n0 && #[trigger] crate::vm::spec_csm::vm_run_csm(p, ctx, v, last, start_config(p, a), Seq::<ChoiceC>::empty(), n)
            == Some((Ended::Match(fd), mp)) && (rd ==> reads_ascii(p, v, start_config(p, a), Seq::<ChoiceC>::empty(), n))
    &&& s == 0 ==> exists|n: nat|
        n <= n0 && #[trigger] crate::vm::spec_csm::vm_run_csm(p, ctx, v, last, start_config(p, a), Seq::<ChoiceC>::empty(), n)
            == Some(
            (
                match vo {
                    Some(o) => o,
                    None => Ended::NoMatch,
                },
                crate::vm::spec::MarkPair { mark: 0, last: mp.last },
            ),
        ) && (rd ==> reads_ascii(p, v, start_config(p, a), Seq::<ChoiceC>::empty(), n))
}

/// A program with a mark-setting verb (BT-mark part 3) is laid out with
/// the mark's words and verbs, so with no skip: `inst_ok`'s verb arm,
/// [`verb_ok`](super::btsim::verb_ok); so is one with a `(*SKIP:NAME)`
/// (BT-skipname-nomark, #2310, `btskipn::skipn_ok`).
pub(crate) proof fn lemma_mark_verbs(is: Seq<Insn>, p: Program<u8>, l: BtLay)
    requires
        bt_code(is, p, l),
        super::btskipn::mk(p),
    ensures
        l.mark,
        l.verbs,
        l.skip.len() == 0,
        super::btsim::mark_lay(p, l),
{
    reveal(inst_ok);
    if !crate::vm::spec::no_mark(p) {
        let k = choose|k: int| 0 <= k < p.insts@.len() && !(#[trigger] crate::vm::spec::mark_name(p, k) is None);
        assert(inst_ok(p, l, k));
        assert(!crate::vm::spec::accept_at(p, k));
    } else {
        let k = choose|k: int| 0 <= k < p.insts@.len() && !(#[trigger] crate::vm::spec::skip_named(p, k) is None);
        assert(inst_ok(p, l, k));
        assert(!crate::vm::spec::accept_at(p, k));
    }
}

/// `mem` for the attempt at `a`.
pub(crate) open spec fn mem_at(mem: BMem, a: int) -> BMem {
    BMem { at: a, ..mem }
}

/// The next start from `e` (BT-F): the bail exit; the no-match exit, the
/// attempt having been at the last start or every start the skip looked
/// at rejected; or the first template for the attempt at the start
/// [`next_start`] says, standing for its whole run, at the calls left.
proof fn lemma_next_step(is: Seq<Insn>, mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>, e: Bm) -> (r: (nat, Bm))
    requires
        bt_code(is, p, l),
        at_next(e, mem, p, l, v),
        mem.at <= mem.hi <= v.s.len(),
        mem.vk == super::btsim::vk_of(l),
    ensures
        r.0 >= 1,
        exec_b(is, e, mem, r.0) == Some(r.1),
        regs_ok(r.1.m),
        l.skip.len() == 0 && r.1.m.pc == nomatch_pc() ==> r.1.blk == e.blk,
        ({
            let b = next_start(mem, l, mem.at, v.s.len() as int);
            ||| r.1.m.pc == bail_pc()
            ||| r.1.m.pc == b3_pc() && mem.at < mem.hi && b == mem.at + 1 && b <= v.s.len() && r.1.blk[B_AT as int] == b
            ||| r.1.m.pc == nomatch_pc() && (mem.at == mem.hi || (l.skip.len() > 0 && (b >= v.s.len() || b > mem.hi)))
            ||| mem.at < mem.hi && mem.at < b <= mem.hi && (l.skip.len() == 0 || b < v.s.len()) && at_head(
                r.1,
                mem_at(mem, b),
                p,
                l,
                v,
                start_config(p, b),
                Seq::<ChoiceC>::empty(),
                w32(r.1.m.x[8]) as nat,
            )
        }),
{
    // BT-scs: the entry's stub's cases stay folded (headroom).
    hide(super::btsim::stub_len);
    lemma_next_code(is, p, l);
    assert(l.skip.len() > 0 || super::btsim::sreads(l) ==> {
        &&& e.m.x[1] == mem.subj.len()
        &&& mem.cls.len() == 256
        &&& forall|u: int| 0 <= u < 256 ==> (#[trigger] mem.cls[u] as int) < l.ncl
        &&& 1 <= l.ncl <= 256
    });
    assert(l.skip.len() > 0 ==> l.skip.len() == l.ncl);
    let (j, d) = lemma_next(is, e, mem, l);
    let a = mem.at;
    let b = next_start(mem, l, a, v.s.len() as int);
    if l.skip.len() > 0 {
        super::btskip::lemma_skip_to(mem, l.skip, a + 1, v.s.len() as int);
    }
    if d.m.pc == bail_pc() || d.m.pc == nomatch_pc() || d.m.pc == b3_pc() {
        return (j, d);
    }
    let m2 = mem_at(mem, b);
    let cfg = start_config(p, b);
    let st = Seq::<ChoiceC>::empty();
    assert(w32(e.m.x[8]) >= next_cost(l) && a < e.m.x[1] && a < e.blk[B_HI as int]);
    assert(l.skip.len() == 0 || (b < e.m.x[1] && b <= e.blk[B_HI as int]));
    vstd::arithmetic::div_mod::lemma_small_mod(d.m.x[8] as nat, 0x1_0000_0000nat);
    assert(w32(d.m.x[8]) <= mem.k);
    assert(d.m.x[1] == e.m.x[1] && d.m.x[4] == e.m.x[4] && d.m.x[6] == e.m.x[6] && d.m.x[7] == e.m.x[7]);
    assert(d.blk == next_blk(e.blk, l, b));
    // The first template stands for the attempt at `b`, the mark unset in
    // a layout with the mark's words (BT-mark part 3).
    assert(l.heads[0] == head0_pc());
    lemma_head_after(e, d, mem, p, l, v, b);
    assert(at_head(d, m2, p, l, v, cfg, st, w32(d.m.x[8]) as nat));
    (j, d)
}

/// A start the skip steps over (BT-F): its unit's class rejected, or at
/// the window's end, it fails within the calls an attempt that ended had.
proof fn lemma_skipped(is: Seq<Insn>, mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>, a: int, r: int)
    requires
        bt_code(is, p, l),
        l.skip.len() > 0,
        mem.subj == v.s,
        mem.cls == l.cls,
        fails_within(p, v, a, mem.k, l.bail, l.ctx),
        0 <= r,
        r >= v.s.len() || !l.skip[mem.cls[mem.subj[r] as int] as int],
    ensures
        fails_within(p, v, r, mem.k, l.bail, l.ctx),
{
    let n0 = choose|n: nat| n <= mem.k && #[trigger] vm_run_cs(p, l.ctx, v, start_config(p, a), Seq::<ChoiceC>::empty(), n) == Some(Ended::NoMatch);
    assert(super::btsim::skip_ok(p, l));
    super::btsim::lemma_skip_no_verb(is, p, l);
    crate::vm::spec::lemma_run_cs_c(p, l.ctx, v, start_config(p, a), Seq::<ChoiceC>::empty(), n0);
    super::btskip::lemma_lead_fuel(p, v, start_config(p, a), n0);
    let kk = super::btsim::lead_end(p, 0);
    if r < v.s.len() {
        let u = v.s[r] as int;
        assert(0 <= u < 256);
        if unit_ok(p, super::btsim::first_item(p), 0, u) {
            // A unit of the bail class: the skip takes its class, unless the
            // program is ASCII-led, whose first test passes no such unit.
            if !super::btsim::in_b(l, u) {
                assert(l.skip[l.cls[u] as int]);
            } else if super::btsim::ascii_led(p) {
                super::btskip::lemma_led_units(p, u);
            }
        }
    }
    super::btskip::lemma_rejected(p, l, v, start_config(p, r));
    super::btsim::lemma_skip_no_verb(is, p, l);
    crate::vm::spec::lemma_run_cs_c(p, l.ctx, v, start_config(p, r), Seq::<ChoiceC>::empty(), (kk + 1) as nat);
    assert(vm_run_cs(p, l.ctx, v, start_config(p, r), Seq::<ChoiceC>::empty(), (kk + 1) as nat) == Some(Ended::NoMatch));
    if l.bail && !led_b(p, v, r) {
        // A start the skip steps over is at a unit below 0x80, which the
        // attempt reads: the skip takes the bail class, or the program is
        // ASCII-led and the unit is not of it.
        if r < v.s.len() {
            let u = v.s[r] as int;
            assert(0 <= u < 256);
            if u >= 0x80 {
                assert(super::btsim::in_b(l, u));
            }
        }
        super::btskip::lemma_rejected_reads(p, l, v, start_config(p, r));
    }
}

/// [`reps_sim`] at every view's memory (BT-view), from
/// `btrep::lemma_reps_sim`.
proof fn lemma_reps_all(is: Seq<Insn>, wm: BMem, p: Program<u8>, l: BtLay)
    requires
        bt_code(is, p, l),
    ensures
        reps_all(is, wm, p, l),
{
    assert forall|w: AttemptView<u8>, x: int| #[trigger] reps_sim(is, mlast(vmem(wm, w), x), p, l, w) by {
        super::btrep::lemma_reps_sim(is, mlast(vmem(wm, w), x), p, l, w);
    }
}

/// The search from the attempt at `mem.at`, standing at its first
/// template with `w32(x8)` calls, to a return `d` in `k` steps: a bail, or
/// [`searched`] over `mem.at..=mem.hi` with the start of the match in
/// `B_AT`, each attempt within `mem.k` calls and, with the bail class,
/// reading below 0x80.
pub(crate) proof fn lemma_search(is: Seq<Insn>, mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>, c: Bm, k: nat, d: Bm)
    requires
        bt_code(is, p, l),
        mem.vk == super::btsim::vk_of(l),
        at_head(c, mem, p, l, v, start_config(p, mem.at), Seq::<ChoiceC>::empty(), w32(c.m.x[8]) as nat),
        mem.at <= mem.hi <= v.s.len(),
        exec_b(is, c, mem, k) == Some(d),
        fin(is, d),
        v.whole == v.s,
        // BT-scs: JS1's facts along the attempt's run (`btscs::runs_ok`),
        // and x12 the whole length (`btscs::x12_runs`), which its
        // `scs_sim` rests on.
        l.scs ==> super::btscs::runs_ok(is, mem, c),
        l.scs ==> super::btscs::x12_runs(is, mem, c),
    ensures
        0 <= d.m.x[0] <= 3,
        // BT-mark part 3: a program with no mark-setting verb answers as
        // the run with static boundaries; one with a mark-setting verb
        // as the run with marks, for one start ([`lemma_search_m`]).
        (!l.mark || !super::btskipn::mk(p)) && d.m.x[0] != 2 ==> searched(p, v, mem.at, mem.hi, mem.k, d.m.x[0], d.blk[B_AT as int], found_of(d.blk, l), l.bail, l.ctx, vans(l, d.blk)),
        super::btskipn::mk(p) && mem.hi == mem.at && d.m.x[0] != 2 ==> searched_m(p, v, mem.at, mem.k, d.m.x[0], found_of(d.blk, l), marks_of(d.blk, l), mem.last, l.ctx, vans(l, d.blk), l.bail),
    decreases k,
{
    if super::btskipn::mk(p) {
        lemma_mark_verbs(is, p, l);
        lemma_search_m(is, mem, p, l, v, c, k, d);
        return;
    }
    let a = mem.at;
    let cfg = start_config(p, a);
    let st = Seq::<ChoiceC>::empty();
    let f = w32(c.m.x[8]) as nat;
    let t = run_t(p, l, v, mem, cfg, st, f);
    // BT-mark part 3: the relation stands for the run with marks; with no
    // mark-setting verb (`bt_code`) its answer is `vm_run_cs`'s.
    super::btsim::lemma_code_no_mark(is, p, l);
    crate::vm::spec_csm::lemma_run_csm_cs(p, l.ctx, v, mem.last, cfg, st, f);
    let te = crate::vm::spec::ended_of(t);
    assert(te == vm_run_cs(p, l.ctx, v, cfg, st, f));
    lemma_reps_all(is, mem, p, l);
    // The attempt's view is the whole one, its memory the window's. A
    // layout that narrows the view passes `lemma_run` its `scs_sim`, over
    // the attempt's run from `c` (BT-scs, `btscs::lemma_scs_sim`).
    assert(mem == vmem(mem, v));
    if l.scs {
        super::btscs::lemma_scs_sim(is, mem, c, v, st, p, l);
    }
    let ok = lemma_run(is, mem, c, 0, v, mem, p, l, v, c, Nx::Head(cfg, st, f), t, k, d);
    assert(f <= mem.k);
    if d.m.x[0] == 2 {
        return;
    }
    if d.m.x[0] == 3 && d.blk[B_AT as int] == a {
        return;
    }
    if d.m.x[0] == 1 && answer(d, l) == te && d.blk[B_AT as int] == a {
        assert(ok);
        assert(finds_within(p, v, a, mem.k, found_of(d.blk, l), l.bail, l.ctx));
        return;
    }
    if d.m.x[0] == 0 && vanswer(d.blk) is Some && vanswer(d.blk) == te {
        // A verb ended the attempt at `a` (BT-verbs).
        assert(ok);
        if l.verbs {
            assert(ends_within(p, v, a, mem.k, l.bail, l.ctx, vans(l, d.blk)->0));
        } else {
            // No verb: the run answers a match or no match.
            super::btsim::lemma_code_no_verb(is, p, l);
            crate::vm::spec::lemma_run_cs_c(p, l.ctx, v, cfg, st, f);
            assert(false);
        }
        return;
    }
    // The attempt at `a` failed: on from the next start.
    let (j, e, x) = choose|j: nat, e: Bm, x: int|
        #![trigger exec_b(is, c, mem, j), at_next(e, mlast(mem, x), p, l, v)]
        j < k && exec_b(is, c, mem, j) == Some(e) && at_next(e, mlast(mem, x), p, l, v) && exec_b(
            is,
            e,
            mem,
            (k - j) as nat,
        ) == Some(d);
    assert(ok);
    assert(fails_within(p, v, a, mem.k, l.bail, l.ctx));
    // The next start carries the last mark the attempt left (BT-mark
    // part 3), over a memory that runs alike.
    let mem1 = mlast(mem, x);
    lemma_exec_b_mem(is, e, mem, mem1, (k - j) as nat);
    let (j2, e2) = lemma_next_step(is, mem1, p, l, v, e);
    lemma_det(is, e, mem1, j2, e2, (k - j) as nat, d);
    let m = (k - j - j2) as nat;
    lemma_exec_b_mem(is, e2, mem1, mem, m);
    assert(exec_b(is, e2, mem, m) == Some(d));
    let b = next_start(mem, l, a, v.s.len() as int);
    lemma_skip_to_last(mem, x, l.skip, a + 1, v.s.len() as int);
    assert(next_start(mem1, l, a, v.s.len() as int) == b);
    if l.skip.len() > 0 {
        super::btskip::lemma_skip_to(mem, l.skip, a + 1, v.s.len() as int);
    }
    // The starts the skip stepped over fail.
    assert forall|r: int| a < r < b implies #[trigger] fails_within(p, v, r, mem.k, l.bail, l.ctx) by {
        assert(l.skip.len() > 0);
        lemma_skipped(is, mem, p, l, v, a, r);
    }
    if e2.m.pc == b3_pc() {
        // The next start's read met the bail class (`btsim::sread_insns`):
        // status 3 with that start in `B_AT`, the one before it failed.
        lemma_b3_ret(is, l, e2, mem, m, d);
        assert forall|r: int| a <= r < d.blk[B_AT as int] implies #[trigger] fails_within(p, v, r, mem.k, l.bail, l.ctx) by {
            assert(r == a);
        }
        return;
    }
    if e2.m.pc == bail_pc() {
        lemma_bail_ret(is, l, e2, mem, m, d);
        return;
    }
    if e2.m.pc == nomatch_pc() {
        lemma_nomatch_ret(is, l, e2, mem, m, d);
        if l.verbs {
            // No verb's outcome: `B_AT` still holds the start (no skip).
            lemma_vend_ret(is, l, e2, mem, m, d);
            assert(d.blk[B_AT as int] == a);
            assert(vanswer(d.blk) is None);
        }
        assert forall|r: int| a <= r <= mem.hi implies #[trigger] fails_within(p, v, r, mem.k, l.bail, l.ctx) by {
            if a < r && r >= b {
                assert(r == v.s.len());
                lemma_skipped(is, mem, p, l, v, a, r);
            }
        }
        return;
    }
    let m2 = mem_at(mem1, b);
    lemma_exec_b_mem(is, e2, mem, m2, m);
    if l.scs {
        // BT-scs: the next attempt's run is on this one's (the step to it
        // reads no last mark).
        lemma_exec_b_mem(is, e, mem1, mem, j2);
        lemma_then(is, c, e, e2, mem, j, j2);
        super::btscs::lemma_runs_ok_from(is, mem, m2, c, j + j2, e2);
        super::btscs::lemma_x12_runs_from(is, mem, m2, c, j + j2, e2);
    }
    lemma_search(is, m2, p, l, v, e2, m, d);
    if d.m.x[0] == 1 || d.m.x[0] == 3 {
        let q = d.blk[B_AT as int];
        assert forall|r: int| a <= r < q implies #[trigger] fails_within(p, v, r, mem.k, l.bail, l.ctx) by {
            if r >= b {
                assert(fails_within(p, v, r, m2.k, l.bail, l.ctx));
            }
        }
    } else if d.m.x[0] == 0 && vans(l, d.blk) is None {
        assert forall|r: int| a <= r <= mem.hi implies #[trigger] fails_within(p, v, r, mem.k, l.bail, l.ctx) by {
            if r >= b {
                assert(fails_within(p, v, r, m2.k, l.bail, l.ctx));
            }
        }
    } else if d.m.x[0] == 0 {
        // A later attempt ended with a verb's outcome (BT-verbs).
        let o = vans(l, d.blk)->0;
        let x = choose|x: int|
            b <= x <= mem.hi && (forall|r: int| b <= r < x ==> #[trigger] fails_within(p, v, r, m2.k, l.bail, l.ctx))
                && #[trigger] ends_within(p, v, x, m2.k, l.bail, l.ctx, o);
        assert forall|r: int| a <= r < x implies #[trigger] fails_within(p, v, r, mem.k, l.bail, l.ctx) by {
            if r >= b {
                assert(fails_within(p, v, r, m2.k, l.bail, l.ctx));
            }
        }
        assert(ends_within(p, v, x, mem.k, l.bail, l.ctx, o));
    }
}

/// [`lemma_search`] for a program with a mark-setting verb (BT-mark part
/// 3): the relation stands for the run with marks ([`run_t`]), from the
/// search's last mark `mem.last`. With the last start at the first
/// (`mem.hi == mem.at`, one start per call), status 1 is the attempt's
/// match with its marks ([`ret_marks`]), and 0 its verb's outcome
/// ([`verb_marks`]) or no match, with `B_LAST`'s last mark: the attempt
/// failed at the next start, which the last start leaves at once with the
/// block as it was ([`super::btrun::lemma_next_hi`]), its `B_LAST` the
/// attempt's ([`blast_ok`]). Past further starts, only the status.
#[verifier::spinoff_prover]
proof fn lemma_search_m(is: Seq<Insn>, mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>, c: Bm, k: nat, d: Bm)
    requires
        bt_code(is, p, l),
        super::btskipn::mk(p),
        mem.vk == super::btsim::vk_of(l),
        at_head(c, mem, p, l, v, start_config(p, mem.at), Seq::<ChoiceC>::empty(), w32(c.m.x[8]) as nat),
        mem.at <= mem.hi <= v.s.len(),
        exec_b(is, c, mem, k) == Some(d),
        fin(is, d),
        v.whole == v.s,
    ensures
        0 <= d.m.x[0] <= 3,
        mem.hi == mem.at && d.m.x[0] != 2 ==> searched_m(p, v, mem.at, mem.k, d.m.x[0], found_of(d.blk, l), marks_of(d.blk, l), mem.last, l.ctx, vans(l, d.blk), l.bail),
    decreases k,
{
    lemma_mark_verbs(is, p, l);
    let a = mem.at;
    let cfg = start_config(p, a);
    let st = Seq::<ChoiceC>::empty();
    let f = w32(c.m.x[8]) as nat;
    let t = run_t(p, l, v, mem, cfg, st, f);
    lemma_reps_all(is, mem, p, l);
    assert(mem == vmem(mem, v));
    assert(!l.scs);
    let ok = lemma_run(is, mem, c, 0, v, mem, p, l, v, c, Nx::Head(cfg, st, f), t, k, d);
    assert(f <= mem.k);
    if d.m.x[0] == 2 {
        return;
    }
    if d.m.x[0] == 3 && d.blk[B_AT as int] == a {
        return;
    }
    if ran_ret(d, l, t, a) {
        // A match: its marks are the block's.
        assert(ok);
        reveal(ret_marks);
        assert(t == Some((Ended::Match(found_of(d.blk, l)), marks_of(d.blk, l))));
        assert(crate::vm::spec_csm::vm_run_csm(p, l.ctx, v, mem.last, cfg, st, f) == t);
        return;
    }
    if ran_verb(d, l, t) {
        // A verb's end: no mark, `B_LAST`'s last mark.
        assert(ok);
        reveal(verb_marks);
        assert(vans(l, d.blk) == vanswer(d.blk));
        assert(t == Some((vanswer(d.blk)->0, crate::vm::spec::MarkPair { mark: 0, last: marks_of(d.blk, l).last })));
        assert(crate::vm::spec_csm::vm_run_csm(p, l.ctx, v, mem.last, cfg, st, f) == t);
        return;
    }
    // The attempt at `a` failed: on to the next start, with the last mark
    // `x` it left.
    assert(ok);
    let (j, e, x) = choose|j: nat, e: Bm, x: int|
        #![trigger exec_b(is, c, mem, j), at_next(e, mlast(mem, x), p, l, v)]
        j < k && exec_b(is, c, mem, j) == Some(e) && at_next(e, mlast(mem, x), p, l, v) && exec_b(
            is,
            e,
            mem,
            (k - j) as nat,
        ) == Some(d) && (l.mark ==> t == nomatch_t(mlast(mem, x)));
    let mem1 = mlast(mem, x);
    lemma_exec_b_mem(is, e, mem, mem1, (k - j) as nat);
    lemma_next_code(is, p, l);
    if mem.hi == a {
        // The last start: the no-match exit, the block as the attempt
        // left it, `B_LAST` its last mark.
        assert(l.skip.len() > 0 ==> l.skip.len() == l.ncl);
        let (j2, e2) = super::btrun::lemma_next_hi(is, e, mem1, l);
        lemma_det(is, e, mem1, j2, e2, (k - j) as nat, d);
        let m = (k - j - j2) as nat;
        lemma_vend_ret(is, l, e2, mem1, m, d);
        reveal(blast_ok);
        lemma_dec_mark(x);
        assert(d.blk[B_AT as int] == a);
        assert(vanswer(d.blk) is None);
        assert(marks_of(d.blk, l).last == x);
        assert(t == Some((Ended::NoMatch, crate::vm::spec::MarkPair { mark: 0, last: marks_of(d.blk, l).last })));
        assert(crate::vm::spec_csm::vm_run_csm(p, l.ctx, v, mem.last, cfg, st, f) == t);
        return;
    }
    let (j2, e2) = lemma_next_step(is, mem1, p, l, v, e);
    lemma_det(is, e, mem1, j2, e2, (k - j) as nat, d);
    let m = (k - j - j2) as nat;
    if e2.m.pc == b3_pc() {
        lemma_b3_ret(is, l, e2, mem1, m, d);
        return;
    }
    if e2.m.pc == bail_pc() {
        lemma_bail_ret(is, l, e2, mem1, m, d);
        return;
    }
    if e2.m.pc == nomatch_pc() {
        lemma_vend_ret(is, l, e2, mem1, m, d);
        return;
    }
    let b = next_start(mem1, l, a, v.s.len() as int);
    let m2 = mem_at(mem1, b);
    lemma_exec_b_mem(is, e2, mem1, m2, m);
    lemma_search_m(is, m2, p, l, v, e2, m, d);
}

// ---- The entry (the code finds the first start) ----

/// [`super::btsim::lead_end`] is within the program.
pub(crate) proof fn lemma_lead_le(p: Program<u8>, k: int)
    requires
        0 <= k <= p.insts@.len(),
    ensures
        super::btsim::lead_end(p, k) <= p.insts@.len(),
    decreases p.insts@.len() - k,
{
    if k < p.insts@.len() && super::btsim::write_inst(p.insts@[k]) {
        lemma_lead_le(p, k + 1);
    }
}

/// [`lemma_skipped`] with no attempt before it: a start the skip steps
/// over fails within the calls when they cover the writes before the
/// first unit test and that test.
proof fn lemma_skipped0(is: Seq<Insn>, mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>, r: int)
    requires
        bt_code(is, p, l),
        l.skip.len() > 0,
        mem.subj == v.s,
        mem.cls == l.cls,
        super::btsim::lead_end(p, 0) + 1 <= mem.k,
        0 <= r,
        r >= v.s.len() || !l.skip[mem.cls[mem.subj[r] as int] as int],
    ensures
        fails_within(p, v, r, mem.k, l.bail, l.ctx),
{
    assert(super::btsim::skip_ok(p, l));
    let kk = super::btsim::lead_end(p, 0);
    if r < v.s.len() {
        let u = v.s[r] as int;
        assert(0 <= u < 256);
        if unit_ok(p, super::btsim::first_item(p), 0, u) {
            // A unit of the bail class: the skip takes its class, unless the
            // program is ASCII-led, whose first test passes no such unit.
            if !super::btsim::in_b(l, u) {
                assert(l.skip[l.cls[u] as int]);
            } else if super::btsim::ascii_led(p) {
                super::btskip::lemma_led_units(p, u);
            }
        }
    }
    super::btskip::lemma_rejected(p, l, v, start_config(p, r));
    super::btsim::lemma_skip_no_verb(is, p, l);
    crate::vm::spec::lemma_run_cs_c(p, l.ctx, v, start_config(p, r), Seq::<ChoiceC>::empty(), (kk + 1) as nat);
    assert(vm_run_cs(p, l.ctx, v, start_config(p, r), Seq::<ChoiceC>::empty(), (kk + 1) as nat) == Some(Ended::NoMatch));
    if l.bail && !led_b(p, v, r) {
        // A start the skip steps over is at a unit below 0x80, which the
        // attempt reads: the skip takes the bail class, or the program is
        // ASCII-led and the unit is not of it.
        if r < v.s.len() {
            let u = v.s[r] as int;
            assert(0 <= u < 256);
            if u >= 0x80 {
                assert(super::btsim::in_b(l, u));
            }
        }
        super::btskip::lemma_rejected_reads(p, l, v, start_config(p, r));
    }
}

/// From `e` at a template-less point with no frame, the first template
/// `d` the next attempt's set-up reached (the start `b` in x2, the
/// variables `start_config` sets in the block): it stands for the attempt
/// at `b`.
proof fn lemma_head_after(e: Bm, d: Bm, mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>, b: int)
    requires
        charges_ok(p, l),
        rel_core(e, mem, p, l, v, Seq::<ChoiceC>::empty()),
        regs_ok(d.m),
        d.m.pc == head0_pc(),
        d.m.x[2] == b,
        0 <= b <= v.s.len(),
        b <= mem.hi,
        d.blk == next_blk(e.blk, l, b),
        d.fr == e.fr,
        d.m.x[1] == e.m.x[1] && d.m.x[4] == e.m.x[4] && d.m.x[6] == e.m.x[6] && d.m.x[7] == e.m.x[7],
        w32(d.m.x[8]) <= mem.k,
        l.heads.len() >= 1 && l.heads[0] == head0_pc(),
        p.insts@.len() >= 1,
        l.nslots == 2 * (p.captures + 1) && l.nregs == p.regs as int,
    ensures
        at_head(d, mem_at(mem, b), p, l, v, start_config(p, b), Seq::<ChoiceC>::empty(), w32(d.m.x[8]) as nat),
{
    let m2 = mem_at(mem, b);
    let cfg = start_config(p, b);
    let st = Seq::<ChoiceC>::empty();
    let bk = d.blk;
    assert(bk[B_AT as int] == b);
    assert(bk[B_HI as int] == e.blk[B_HI as int]);
    assert(bk[super::btenc::B_OFFSET as int] == e.blk[super::btenc::B_OFFSET as int]);
    assert(bk[super::btenc::B_NOTEMPTY as int] == e.blk[super::btenc::B_NOTEMPTY as int]);
    assert(bk[super::btenc::B_NOTEMPTY_ATSTART as int] == e.blk[super::btenc::B_NOTEMPTY_ATSTART as int]);
    assert(bk[super::btenc::B_ENDANCHORED as int] == e.blk[super::btenc::B_ENDANCHORED as int]);
    assert(bk[super::btenc::B_NOTBOL as int] == e.blk[super::btenc::B_NOTBOL as int]);
    assert(bk[super::btenc::B_NOTEOL as int] == e.blk[super::btenc::B_NOTEOL as int]);
    assert(bk[super::btenc::B_FLOOR as int] == e.blk[super::btenc::B_FLOOR as int]);
    assert(bk[B_UNSET as int] == e.blk[B_UNSET as int]);
    assert(bk[B_ZERO as int] == e.blk[B_ZERO as int]);
    assert forall|j: int| 0 <= j < l.data.len() implies #[trigger] bk[super::btsim::d0(l) + j] == l.data[j] by {
        assert(e.blk[super::btsim::d0(l) + j] == l.data[j]);
    }
    assert forall|j: int| 0 <= j < bk.len() implies 0 <= #[trigger] bk[j] < m64() by {
        assert(0 <= e.blk[j] < m64());
    }
    // The variables hold the attempt's first configuration.
    assert(cfg.slots.len() == l.nslots);
    assert forall|j: int| 0 <= j < l.nslots implies #[trigger] bk[V0 + j] == enc_slot(cfg.slots[j]) by {
        assert(bk[V0 + j] == e.blk[B_UNSET as int]);
    }
    assert forall|r: int| 0 <= r < l.nregs implies #[trigger] bk[V0 + l.nslots + r] == cfg.regs[r] by {
        assert(bk[V0 + l.nslots + r] == e.blk[B_ZERO as int]);
    }
    if l.mark {
        // BT-mark part 3: the mark unset as the slots are, `B_LAST` kept.
        assert(bk[super::btsim::vmark(l)] == e.blk[B_UNSET as int]);
        assert(enc_mark(cfg.mark) == enc_slot(None));
        assert(bk[super::btsim::blast(l)] == e.blk[super::btsim::blast(l)]);
        lemma_blast_keep(e.blk, bk, l, mem.last);
    }
    assert(vars_enc(bk, l, cfg));
    lemma_fw(l, 0);
    assert(stack_enc(d.fr, p, l, st));
    assert(rel_core(d, m2, p, l, v, st));
    reveal(charges_ok);
}

/// The search from the entry's stub's skip (`btsim::stub_insns`): `c` at
/// the skip with the call's start `mem.at` in x2, to a return `d` in `k`
/// steps: a bail, or [`searched`] over `mem.at..=mem.hi`, the starts the
/// skip steps over first failing within the calls (they cover the writes
/// before the first unit test and that test).
proof fn lemma_entry(is: Seq<Insn>, mem: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>, c: Bm, k: nat, d: Bm)
    requires
        bt_code(is, p, l),
        l.skip.len() > 0,
        rel_core(c, mem, p, l, v, Seq::<ChoiceC>::empty()),
        c.m.pc == next_pc(l) + 10,
        c.m.x[2] == mem.at,
        0 <= mem.at <= mem.hi <= v.s.len(),
        mem.vk == super::btsim::vk_of(l),
        super::btsim::lead_end(p, 0) + 1 <= mem.k,
        exec_b(is, c, mem, k) == Some(d),
        fin(is, d),
        v.whole == v.s,
    ensures
        0 <= d.m.x[0] <= 3,
        // BT-mark part 3: a program with a skip has no mark-setting verb
        // ([`lemma_mark_verbs`]).
        !super::btskipn::mk(p),
        d.m.x[0] != 2 ==> searched(p, v, mem.at, mem.hi, mem.k, d.m.x[0], d.blk[B_AT as int], found_of(d.blk, l), l.bail, l.ctx, vans(l, d.blk)),
{
    // BT-scs: a layout with a skip does not narrow the view.
    super::btscs::lemma_skip_noscs(p, l);
    if super::btskipn::mk(p) {
        lemma_mark_verbs(is, p, l);
    }
    lemma_next_code(is, p, l);
    let a = mem.at;
    let end = v.s.len() as int;
    assert(super::btsim::skip_ok(p, l));
    assert(super::btskip::skip_mem(c, mem, l));
    let (j, e2) = super::btrun::lemma_entry_skip(is, c, mem, l);
    let b = super::btskip::skip_to(mem, l.skip, a, end);
    super::btskip::lemma_skip_to(mem, l.skip, a, end);
    assert forall|r: int| a <= r < b implies #[trigger] fails_within(p, v, r, mem.k, l.bail, l.ctx) by {
        lemma_skipped0(is, mem, p, l, v, r);
    }
    lemma_det(is, c, mem, j, e2, k, d);
    let m = (k - j) as nat;
    if e2.m.pc == bail_pc() {
        lemma_bail_ret(is, l, e2, mem, m, d);
        return;
    }
    if e2.m.pc == nomatch_pc() {
        lemma_nomatch_ret(is, l, e2, mem, m, d);
        assert forall|r: int| a <= r <= mem.hi implies #[trigger] fails_within(p, v, r, mem.k, l.bail, l.ctx) by {
            if r >= b {
                assert(r == end);
                lemma_skipped0(is, mem, p, l, v, r);
            }
        }
        return;
    }
    vstd::arithmetic::div_mod::lemma_small_mod(e2.m.x[8] as nat, 0x1_0000_0000nat);
    lemma_head_after(c, e2, mem, p, l, v, b);
    let m2 = mem_at(mem, b);
    lemma_exec_b_mem(is, e2, mem, m2, m);
    lemma_search(is, m2, p, l, v, e2, m, d);
    if d.m.x[0] == 1 || d.m.x[0] == 3 {
        let q = d.blk[B_AT as int];
        assert forall|r: int| a <= r < q implies #[trigger] fails_within(p, v, r, mem.k, l.bail, l.ctx) by {
            if r >= b {
                assert(fails_within(p, v, r, m2.k, l.bail, l.ctx));
            }
        }
    } else if d.m.x[0] == 0 {
        assert forall|r: int| a <= r <= mem.hi implies #[trigger] fails_within(p, v, r, mem.k, l.bail, l.ctx) by {
            if r >= b {
                assert(fails_within(p, v, r, m2.k, l.bail, l.ctx));
            }
        }
    }
}

/// BT-link S2: a recursion layout's stub zeroes the link
/// (`btsim::lz_insns`) at `c`: two steps, x11 and the link's word 0, and
/// [`rel_core`] of the empty stack (`btlink::lemma_link_empty`).
proof fn lemma_entry_lz(is: Seq<Insn>, c: Bm, m0: BMem, p: Program<u8>, l: BtLay, v: AttemptView<u8>) -> (d: Bm)
    requires
        rel_nl(c, m0, p, l, v, Seq::<ChoiceC>::empty()),
        l.rec,
        0 <= c.m.pc,
        c.m.pc + 2 <= is.len(),
        is[c.m.pc] == (Insn::LdrBlk { t: 11, k: B_ZERO }),
        is[c.m.pc + 1] == (Insn::StrBlk { t: 11, k: super::btsim::blink(l) as u32 }),
    ensures
        exec_b(is, c, m0, 2) == Some(d),
        d.m == (super::check::Mach { x: c.m.x.update(11, 0), pc: c.m.pc + 2, ..c.m }),
        d.fr == c.fr,
        d.blk == c.blk.update(super::btsim::blink(l), 0),
        forall|j: int| 0 <= j < c.blk.len() && j != super::btsim::blink(l) ==> #[trigger] d.blk[j] == c.blk[j],
        rel_core(d, m0, p, l, v, Seq::<ChoiceC>::empty()),
{
    let st0 = Seq::<ChoiceC>::empty();
    assert(call_words(c.blk, v));
    lemma_s_ldr(is, c, m0, 11, B_ZERO);
    let c1 = exec_b(is, c, m0, 1)->0;
    assert(c1.m.x[11] == 0);
    assert(regs_ok(c1.m));
    assert(rel_nl(c1, m0, p, l, v, st0));
    let d = super::btlink::lemma_s_link_str(is, c1, m0, p, l, v, st0, 11);
    lemma_then(is, c, c1, d, m0, 1, 1);
    super::btlink::lemma_link_empty(d.fr, m0.frames, p, l);
    assert(d.m.x =~= c.m.x.update(11, 0));
    d
}

/// [`lemma_bt_native`] with a skip, from `c1` past the entry's `bti c`:
/// `b` to the entry's stub, the calls and the heap figure (BT-link S2:
/// with recursion, the link's zero), and the skip from the call's start
/// ([`lemma_entry`]).
proof fn lemma_bt_entry_stub(
    is: Seq<Insn>,
    p: Program<u8>,
    l: BtLay,
    mem: BMem,
    v: AttemptView<u8>,
    e: BtEnv,
    c0: Bm,
    c1: Bm,
    m0: BMem,
    k: nat,
    d: Bm,
)
    requires
        bt_code(is, p, l),
        l.skip.len() > 0,
        entry_bt(c0.m, e),
        bt_entry(c0, mem, l, v, e, p),
        m0 == (BMem { at: c0.m.x[2], hi: c0.blk[B_HI as int], k: bt_fuel(c0) as int, ..mem }),
        super::btsim::lead_end(p, 0) + 1 <= bt_fuel(c0),
        at_code(is, 0, prologue_insns(l)),
        is[1] == super::btsim::b_to(1, super::btsim::entry_pc(l)),
        exec_b(is, c0, m0, 1) == Some(c1),
        c1.m.x == c0.m.x && c1.m.pc == 1 && c1.blk == c0.blk && c1.fr == c0.fr && c1.m.fa == c0.m.fa && c1.m.fb == c0.m.fb,
        exec_b(is, c0, m0, k) == Some(d),
        fin(is, d),
    ensures
        0 <= d.m.x[0] <= 3,
        !super::btskipn::mk(p),
        d.m.x[0] != 2 ==> searched(p, v, m0.at, m0.hi, m0.k, d.m.x[0], d.blk[B_AT as int], found_of(d.blk, l), l.bail, l.ctx, vans(l, d.blk)),
{
    // BT-scs: a layout with a skip does not narrow the view.
    super::btscs::lemma_skip_noscs(p, l);
    let sp = super::btsim::stub_pc(l);
    let nq = next_pc(l);
    super::btrun::lemma_next_at(is, l);
    lemma_next_code(is, p, l);
    let t = super::btsim::stub_insns(sp, l);
    let n = 3 + super::btsim::lz_len(l);
    let bb = super::btsim::b_to(sp + n - 1, nq + 10);
    if l.rec {
        assert(t =~= seq![
            Insn::LdrBlk { t: 8, k: B_CALLS },
            Insn::LdrBlk { t: 13, k: B_HEAP },
            Insn::LdrBlk { t: 11, k: B_ZERO },
            Insn::StrBlk { t: 11, k: super::btsim::blink(l) as u32 },
            bb,
        ]);
    } else {
        assert(t =~= seq![Insn::LdrBlk { t: 8, k: B_CALLS }, Insn::LdrBlk { t: 13, k: B_HEAP }, bb]);
    }
    assert(t.len() == n);
    assert forall|j: int| 0 <= j < n implies is[sp + j] == t[j] by {
        lemma_at(is, sp, t, j);
    }
    lemma_s_b(is, c1, m0, sp);
    let c2 = exec_b(is, c1, m0, 1)->0;
    lemma_s_ldr(is, c2, m0, 8, B_CALLS);
    let c3 = exec_b(is, c2, m0, 1)->0;
    lemma_s_ldr(is, c3, m0, 13, B_HEAP);
    let c4 = exec_b(is, c3, m0, 1)->0;
    lemma_then(is, c0, c1, c2, m0, 1, 1);
    lemma_then(is, c0, c2, c3, m0, 2, 1);
    lemma_then(is, c0, c3, c4, m0, 3, 1);
    let st0 = Seq::<ChoiceC>::empty();
    lemma_fw(l, 0);
    assert(regs_ok(c4.m));
    assert(w32(c4.m.x[8]) == bt_fuel(c0));
    lemma_prefix_refl(v.s);
    super::btscs::lemma_rs_inv_empty(l, v.whole.len() as int);
    super::btscs::lemma_vs_inv_none(l, v);
    // BT-link S2: with recursion, the link's zero.
    let c4b = if l.rec {
        assert(rel_nl(c4, m0, p, l, v, st0));
        let c = lemma_entry_lz(is, c4, m0, p, l, v);
        lemma_then(is, c0, c4, c, m0, 4, 2);
        c
    } else {
        assert(rel_core(c4, m0, p, l, v, st0));
        c4
    };
    let j: nat = if l.rec {
        6
    } else {
        4
    };
    assert(exec_b(is, c0, m0, j) == Some(c4b));
    assert(c4b.m.pc == sp + n - 1);
    lemma_s_b(is, c4b, m0, nq + 10);
    let c5 = exec_b(is, c4b, m0, 1)->0;
    lemma_then(is, c0, c4b, c5, m0, j, 1);
    assert(rel_core(c5, m0, p, l, v, st0));
    lemma_det(is, c0, m0, j + 1, c5, k, d);
    lemma_entry(is, m0, p, l, v, c5, (k - (j + 1)) as nat, d);
}

/// [`lemma_bt_native`] for a recursion layout without a skip (BT-link
/// S2), from `c1` past the entry's `bti c`: `b` to the entry's stub, the
/// calls and the heap figure, the link's zero ([`lemma_entry_lz`]), and
/// `b` to the first template ([`lemma_search`]).
proof fn lemma_bt_entry_rec(
    is: Seq<Insn>,
    p: Program<u8>,
    l: BtLay,
    mem: BMem,
    v: AttemptView<u8>,
    e: BtEnv,
    c0: Bm,
    c1: Bm,
    m0: BMem,
    k: nat,
    d: Bm,
)
    requires
        bt_code(is, p, l),
        l.skip.len() == 0,
        l.rec,
        entry_bt(c0.m, e),
        bt_entry(c0, mem, l, v, e, p),
        m0 == (BMem { at: c0.m.x[2], hi: c0.blk[B_HI as int], k: bt_fuel(c0) as int, ..mem }),
        at_code(is, 0, prologue_insns(l)),
        is[1] == super::btsim::b_to(1, super::btsim::entry_pc(l)),
        exec_b(is, c0, m0, 1) == Some(c1),
        c1.m.x == c0.m.x && c1.m.pc == 1 && c1.blk == c0.blk && c1.fr == c0.fr && c1.m.fa == c0.m.fa && c1.m.fb == c0.m.fb,
        exec_b(is, c0, m0, k) == Some(d),
        fin(is, d),
    ensures
        0 <= d.m.x[0] <= 3,
        (!l.mark || !super::btskipn::mk(p)) && d.m.x[0] != 2 ==> searched(p, v, m0.at, m0.hi, m0.k, d.m.x[0], d.blk[B_AT as int], found_of(d.blk, l), l.bail, l.ctx, vans(l, d.blk)),
        super::btskipn::mk(p) && m0.hi == m0.at && d.m.x[0] != 2 ==> searched_m(p, v, m0.at, m0.k, d.m.x[0], found_of(d.blk, l), marks_of(d.blk, l), m0.last, l.ctx, vans(l, d.blk), l.bail),
{
    // A recursion layout does not narrow the view.
    super::btlink::lemma_rec_excl(is, p, l);
    let sp = super::btsim::stub_pc(l);
    super::btrun::lemma_next_at(is, l);
    lemma_next_code(is, p, l);
    let t = super::btsim::stub_insns(sp, l);
    let ch = super::btsim::chg_insns(sp + 2, 1);
    assert(t =~= seq![
        Insn::LdrBlk { t: 8, k: B_CALLS },
        Insn::LdrBlk { t: 13, k: B_HEAP },
        ch[0],
        ch[1],
        Insn::LdrBlk { t: 11, k: B_ZERO },
        Insn::StrBlk { t: 11, k: super::btsim::blink(l) as u32 },
        super::btsim::b_to(sp + 6, head0_pc()),
    ]);
    assert(t.len() == 7);
    assert forall|j: int| 0 <= j < 7 implies is[sp + j] == t[j] by {
        lemma_at(is, sp, t, j);
    }
    assert(at_code(is, sp + 2, ch)) by {
        assert forall|j: int| 0 <= j < 2 implies #[trigger] is[sp + 2 + j] == ch[j] by {
            assert(is[sp + (2 + j)] == t[2 + j]);
        }
    }
    lemma_s_b(is, c1, m0, sp);
    let c2 = exec_b(is, c1, m0, 1)->0;
    lemma_s_ldr(is, c2, m0, 8, B_CALLS);
    let c3 = exec_b(is, c2, m0, 1)->0;
    lemma_s_ldr(is, c3, m0, 13, B_HEAP);
    let c4 = exec_b(is, c3, m0, 1)->0;
    lemma_then(is, c0, c1, c2, m0, 1, 1);
    lemma_then(is, c0, c2, c3, m0, 2, 1);
    lemma_then(is, c0, c3, c4, m0, 3, 1);
    let at = c0.m.x[2];
    let f = bt_fuel(c0);
    let cfg0 = start_config(p, at);
    let st0 = Seq::<ChoiceC>::empty();
    lemma_fw(l, 0);
    reveal(charges_ok);
    assert(regs_ok(c4.m));
    assert(w32(c4.m.x[8]) == f);
    // A call's charge (`btsim::lz_insns`): the bail exit with none left.
    assert(is.len() <= 0x3_FFFF);
    let (jc, c4c) = super::btrun::lemma_charge(is, c4, m0, sp + 2, 1);
    lemma_then(is, c0, c4, c4c, m0, 4, jc);
    if c4c.m.pc == super::btsim::bail_pc() {
        lemma_det(is, c0, m0, 6, c4c, k, d);
        lemma_bail_ret(is, l, c4c, m0, (k - 6) as nat, d);
        return;
    }
    assert(c4c.m.x[8] == f - 1);
    vstd::arithmetic::div_mod::lemma_small_mod((f - 1) as nat, 0x1_0000_0000nat);
    assert(w32(c4c.m.x[8]) == f - 1);
    lemma_prefix_refl(v.s);
    super::btscs::lemma_rs_inv_empty(l, v.whole.len() as int);
    super::btscs::lemma_vs_inv_none(l, v);
    assert(rel_nl(c4c, m0, p, l, v, st0));
    let c6 = lemma_entry_lz(is, c4c, m0, p, l, v);
    lemma_then(is, c0, c4c, c6, m0, 6, 2);
    lemma_s_b(is, c6, m0, head0_pc());
    let c7 = exec_b(is, c6, m0, 1)->0;
    lemma_then(is, c0, c6, c7, m0, 8, 1);
    assert(rel_core(c7, m0, p, l, v, st0));
    // The variables are not the link's word.
    assert(vars_enc(c0.blk, l, cfg0));
    assert forall|j: int| 0 <= j < l.nslots implies #[trigger] c7.blk[V0 + j] == c0.blk[V0 + j] by {}
    assert forall|r: int| 0 <= r < l.nregs implies #[trigger] c7.blk[V0 + l.nslots + r] == c0.blk[V0 + l.nslots + r] by {}
    assert(vars_enc(c7.blk, l, cfg0));
    assert(at_head(c7, m0, p, l, v, cfg0, st0, f));
    lemma_det(is, c0, m0, 9, c7, k, d);
    lemma_search(is, m0, p, l, v, c7, (k - 9) as nat, d);
}

// ---- The theorem ----

/// What the caller sets up for a search: the window (shorter than
/// `usize::MAX`), the class map, the frame region's base and room, every
/// word 64-bit, the block's call and data words, for code without a next
/// start's skip its variables holding the first configuration of the
/// attempt at the entry's position (with one, the entry's stub enters
/// the skip, whose set-up writes them), that position in `B_AT`, and the last start in `B_HI`, at most the window's
/// length.
pub(crate) open spec fn bt_entry(c0: Bm, mem: BMem, l: BtLay, v: AttemptView<u8>, e: BtEnv, p: Program<u8>) -> bool {
    &&& mem.subj == v.s
    &&& v.whole == v.s
    &&& e.len == v.s.len()
    &&& v.true_end == v.s.len()
    &&& v.s.len() < 0x8000_0000_0000_0000
    &&& v.s.len() < usize::MAX
    &&& mem.cls == l.cls
    &&& mem.fold == l.fold
    &&& mem.vk == super::btsim::vk_of(l)
    &&& mem.frames == e.frames
    &&& 8 * c0.fr.len() >= e.limit - e.frames
    &&& forall|i: int| 0 <= i < c0.fr.len() ==> 0 <= #[trigger] c0.fr[i] < m64()
    &&& forall|j: int| 0 <= j < c0.blk.len() ==> 0 <= #[trigger] c0.blk[j] < m64()
    &&& data_in(c0.blk, l)
    &&& call_words(c0.blk, v)
    &&& l.skip.len() == 0 ==> vars_enc(c0.blk, l, start_config(p, c0.m.x[2]))
    &&& c0.blk[B_AT as int] == c0.m.x[2]
    &&& c0.m.x[2] <= c0.blk[B_HI as int] <= v.s.len()
    // BT-mark part 3: in a layout with the mark's words, `B_LAST` holds
    // the search's last mark.
    &&& l.mark ==> blast_ok(c0.blk, l, mem.last)
}

/// The fuel the call's word gives: the calls w8 starts with.
pub(crate) open spec fn bt_fuel(c0: Bm) -> nat {
    w32(c0.blk[B_CALLS as int]) as nat
}

/// JS3' for layer 1 ([`lemma_bt_native`]), the search (BT-F): the code
/// `is`, certified (`cert_bt`) and the templates of `p` (`bt_code`), run
/// from the entry to a return `d`, reports status 0, 1, 2 or 3. With 0, 1
/// or 3 it answers [`searched`] over the starts from the entry's position
/// to the block's `B_HI`, each attempt (`vm_run_c` from `start_config`)
/// within the calls the call's word gives ([`bt_fuel`]): 1 the leftmost
/// start whose attempt matches, in `B_AT`, with its match ([`found_of`]:
/// the start, the end and the slots from the block), 0 none, 3 (a unit of
/// the bail class read) every start before the one in `B_AT` failing and
/// that one not decided. With the bail class (`l.bail`) each of those
/// attempts read only units below 0x80 (`btutf::reads_ascii`), the link
/// to the read-set theorem. With 2 (a bail) it promises nothing of the VM,
/// and, as at any return, the block's words outside the certificate's
/// store range are kept (`btrun::lemma_bt_stores`), so the caller reruns
/// the search on the VM.
/// Every attempt's calls come out of the one count: the code never charges
/// fewer calls to an attempt than the VM does.
pub(crate) proof fn lemma_bt_native(
    ws: Seq<u32>,
    is: Seq<Insn>,
    fs: Seq<Facts>,
    sh: Shape,
    p: Program<u8>,
    l: BtLay,
    mem: BMem,
    v: AttemptView<u8>,
    e: BtEnv,
    c0: Bm,
    k: nat,
)
    requires
        cert_bt(ws, is, fs, sh),
        sized_b(c0, mem, e, sh),
        bt_code(is, p, l),
        entry_bt(c0.m, e),
        bt_entry(c0, mem, l, v, e, p),
        exec_b(is, c0, mem, k) is Some,
        fin(is, exec_b(is, c0, mem, k)->0),
        l.skip.len() > 0 ==> super::btsim::lead_end(p, 0) + 1 <= bt_fuel(c0),
        // BT-scs: a layout that narrows the view holds the whole length
        // in x12, and its call has `NOTEOL` off and the subject within
        // its end (the C side refuses the rest; JS8).
        l.scs ==> sh.x12 && sh.slo == B_END && !v.noteol && v.whole.len() <= v.end,
    ensures
        ({
            let d = exec_b(is, c0, mem, k)->0;
            &&& stores_ok(d, c0, sh)
            &&& 0 <= d.m.x[0] <= 3
            // BT-mark part 3: with a mark-setting verb, the run with
            // marks from `B_LAST`'s last mark, for a call of one start.
            &&& super::btskipn::mk(p) && c0.blk[B_HI as int] == c0.m.x[2] && d.m.x[0] != 2 ==> searched_m(
                p,
                v,
                c0.m.x[2],
                bt_fuel(c0) as int,
                d.m.x[0],
                found_of(d.blk, l),
                marks_of(d.blk, l),
                mem.last,
                l.ctx,
                vans(l, d.blk),
                l.bail,
            )
            &&& (!l.mark || !super::btskipn::mk(p)) && d.m.x[0] != 2 ==> searched(
                p,
                v,
                c0.m.x[2],
                c0.blk[B_HI as int],
                bt_fuel(c0) as int,
                d.m.x[0],
                d.blk[B_AT as int],
                found_of(d.blk, l),
                l.bail,
                l.ctx,
                vans(l, d.blk),
            )
        }),
{
    let d = exec_b(is, c0, mem, k)->0;
    lemma_bt_stores(ws, is, fs, sh, e, c0, mem, k);
    let at = c0.m.x[2];
    let f = bt_fuel(c0);
    let m0 = BMem { at, hi: c0.blk[B_HI as int], k: f as int, ..mem };
    lemma_exec_b_mem(is, c0, mem, m0, k);
    // The prologue: `bti c`, then on to the entry.
    lemma_at(is, 0, prologue_insns(l), 0);
    lemma_at(is, 0, prologue_insns(l), 1);
    lemma_s(is, c0, m0, Insn::Bti);
    reveal(super::check::step_bt);
    let c1 = exec_b(is, c0, m0, 1)->0;
    assert(c1.m.x == c0.m.x && c1.m.pc == 1 && c1.blk == c0.blk && c1.fr == c0.fr);
    if l.scs {
        // BT-scs: the entry's stub copies the whole length into x12.
        super::btscs::lemma_scs_noskip(p, l);
        super::btscs::lemma_bt_entry_x12(ws, is, fs, sh, p, l, mem, v, e, c0, c1, m0, k, d);
        // BT-mark part 3: a layout that narrows the view has no mark's
        // words, so its program no mark-setting verb (`btsim::mark_lay`).
        if super::btskipn::mk(p) {
            lemma_mark_verbs(is, p, l);
        }
        return;
    }
    if l.skip.len() > 0 {
        lemma_bt_entry_stub(is, p, l, mem, v, e, c0, c1, m0, k, d);
        return;
    }
    if l.rec {
        // BT-link S2: a recursion layout enters through its stub, which
        // zeroes the link.
        lemma_bt_entry_rec(is, p, l, mem, v, e, c0, c1, m0, k, d);
        return;
    }
    // Without a skip: the calls and the heap figure, then the first template.
    lemma_at(is, 0, prologue_insns(l), 8);
    lemma_at(is, 0, prologue_insns(l), 9);
    lemma_s_b(is, c1, m0, 8);
    let c2 = exec_b(is, c1, m0, 1)->0;
    lemma_s_ldr(is, c2, m0, 8, B_CALLS);
    let c3 = exec_b(is, c2, m0, 1)->0;
    lemma_s_ldr(is, c3, m0, 13, B_HEAP);
    let c4 = exec_b(is, c3, m0, 1)->0;
    lemma_then(is, c0, c1, c2, m0, 1, 1);
    lemma_then(is, c0, c2, c3, m0, 2, 1);
    lemma_then(is, c0, c3, c4, m0, 3, 1);
    let cfg0 = start_config(p, at);
    let st0 = Seq::<ChoiceC>::empty();
    lemma_fw(l, 0);
    reveal(charges_ok);
    assert(regs_ok(c4.m));
    assert(w32(c4.m.x[8]) == f);
    lemma_prefix_refl(v.s);
    super::btscs::lemma_rs_inv_empty(l, v.whole.len() as int);
    super::btscs::lemma_vs_inv_none(l, v);
    assert(rel_core(c4, m0, p, l, v, st0));
    assert(at_head(c4, m0, p, l, v, cfg0, st0, f));
    lemma_det(is, c0, m0, 4, c4, k, d);
    lemma_search(is, m0, p, l, v, c4, (k - 4) as nat, d);
}

} // verus!
