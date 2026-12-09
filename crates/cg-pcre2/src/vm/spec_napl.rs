//! Non-atomic positive lookarounds in the state model (VS-napl, #1796):
//! `(*napla:...)`, `(?*...)`, and outside UTF mode a fixed-length
//! `(*naplb:...)` or `(?<*...)` (proof and spec only).
//!
//! Such a lookaround's `LookEnd` keeps its body's choice points, as the VM
//! does (`vm/assert.rs`'s module doc): it goes on past the `LookEnd` at the
//! position the lookaround started, and pushes a closed marker
//! ([`closed_mark`]) over the body's choice points, as `assert::reclose`
//! pushes a closed frame. The marker is a lookaround's mark at
//! instruction -1, which no program has, so that no existing rule reads
//! it as a lookaround's ([`spec::mark_neg`](super::spec::mark_neg) and
//! [`spec::mark_cond`](super::spec::mark_cond) ask for an instruction of
//! the program, and so do the verbs' and `(*ACCEPT)`'s scans): its
//! position is the index of the lookaround's own mark below it.
//!
//! - Backtracking onto the marker goes on backtracking, into the body, a
//!   step on (`vm_back_cv`'s mark arm, as for an atomic group's mark), as
//!   `assert::backtrack` goes on past a closed frame. Backtracking onto
//!   the lookaround's own mark means its body failed, and the lookaround
//!   fails, as a positive one does.
//! - A group's end that meets the marker first skips it with every choice
//!   point down to and including the lookaround's mark ([`top_open`]), as
//!   `assert::find_open` skips a closed frame in one step.
//!
//! [`napl_step`] runs these where [`spec::group_step`](super::spec::group_step)
//! and [`spec::cond_step`](super::spec::cond_step) are `Stuck`: the
//! `LookStart` of a [`look_n_at`] lookaround, which is not a
//! `spec::look_g_at` one, and a group's end whose topmost mark
//! (`spec::top_mark`) is a closed marker or a [`look_n_at`] lookaround's.
//! Native code takes them outside UTF mode in a [`napl_prog`] program
//! (BT-napl, #1840; verus/theorems/JIT-LOOK-napl-bt.md).

#[cfg(verus_keep_ghost)]
use super::prog::{Inst, LookKind, Program};
#[cfg(verus_keep_ghost)]
use super::spec::{
    AttemptView, ChoiceC, Config, GroupNext, MarkKind, look_g_at, look1_at, mark_neg, moved,
    no_look_c, no_recurse, passed, rv_verbs, snap, top_mark,
};
#[cfg(verus_keep_ghost)]
use super::spec::{frame_passed, lemma_snap_passed, snap_of, snaps};
#[cfg(verus_keep_ghost)]
use super::stack::{Frame, Undo};
#[cfg(verus_keep_ghost)]
use super::witness::wt_prog;
#[cfg(verus_keep_ghost)]
use super::witness::{
    alpha, closed_look, closed_to, closes, inl, nonatomic_look, open_look, opener,
};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::CodeUnit;
use vstd::prelude::*;

verus! {

// ---- The lookarounds ----

/// A non-atomic positive lookaround the state model runs (VS-napl): at
/// `pc`, a `LookStart` that is neither atomic nor negative and not a
/// condition, ahead, or behind by one length (in UTF mode, of at most
/// `btlookn::LOOKN_MAX` characters, `spec_lbu::behind_ok`, as a group
/// lookbehind: N-lb-0 and N-lb-w, #2402), whose
/// `LookEnd` is past it, and that is not a one-step lookaround
/// (`spec::look1_at`). None is a `spec::look_g_at` lookaround, which is
/// atomic or negative, nor a `spec::look_c_at` condition. A lookahead
/// whose body is one local item is left out: backtracking that resumes at
/// one whose item fails goes on at once (`exec::look1_fails_at`), a step
/// where the state model would take its mark's four.
pub(crate) open spec fn look_n_at<U>(prog: Program<U>, pc: int) -> bool {
    &&& 0 <= pc < prog.insts@.len()
    &&& !look1_at(prog, pc)
    &&& match prog.insts@[pc] {
        Inst::LookStart { look, end, cond_no } => cond_no is None && !look.atomic && !look.negated && pc < end
            < prog.insts@.len() && prog.insts@[end as int] is LookEnd && match look.kind {
            LookKind::Ahead => !(end as int == pc + 2 && super::spec::local_item(prog.insts@[pc + 1])),
            LookKind::Behind { min, max } => min == max && super::spec_lbu::behind_ok(prog, max),
            _ => false,
        },
        _ => false,
    }
}

/// [`look_n_at`], opaque: what the machine's run loop and its fuel
/// (`exec::turn_u`) read of an instruction, so that they do not unfold
/// it at every step.
#[verifier::opaque]
pub(crate) open spec fn look_n_hid<U>(prog: Program<U>, pc: int) -> bool {
    look_n_at(prog, pc)
}

/// What [`look_n_hid`] says of the instruction at `pc`: a `LookStart`.
pub(crate) proof fn lemma_look_n_hid<U>(prog: Program<U>, pc: int)
    ensures
        look_n_hid(prog, pc) ==> 0 <= pc < prog.insts@.len() && prog.insts@[pc] is LookStart,
        look_n_hid(prog, pc) ==> !look_g_at(prog, pc) && !super::spec::look_c_at(prog, pc) && !look1_at(prog, pc),
{
    reveal(look_n_hid);
    if look_n_at(prog, pc) {
        lemma_look_n_apart(prog, pc);
    }
}

/// `prog` has no [`look_n_at`] lookaround and (VS-vlb) no
/// `spec_vlb::look_v_at` lookbehind: the programs native code and the
/// state model's other runs (`vm_run_c`, `vm_run_cs`) are related to
/// `vm_run_cv` over, as neither [`napl_step`] nor `spec_vlb::vlb_step`
/// runs in them.
pub(crate) open spec fn no_napl<U>(prog: Program<U>) -> bool {
    forall|k: int|
        #![trigger look_n_at(prog, k)]
        #![trigger super::spec_vlb::look_v_at(prog, k)]
        0 <= k < prog.insts@.len() ==> !look_n_at(prog, k) && !super::spec_vlb::look_v_at(prog, k)
}

/// `prog` has no [`look_n_at`] lookaround (the first half of [`no_napl`]):
/// [`napl_prog`] has one.
pub(crate) open spec fn no_look_n<U>(prog: Program<U>) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() ==> !#[trigger] look_n_at(prog, k)
}

/// `inst` is a `LookStart` that is neither atomic nor negative and no
/// condition's (VS-napl-cs, #1841): every [`look_n_at`] lookaround's,
/// and every other non-atomic positive one's (a lookahead of one local
/// item, a variable-length or UTF-mode lookbehind), none of which native
/// code takes outside [`napl_prog`]. What `spec::plain` and
/// `linear::native::btsim::lay_nc` read ([`no_na`]), as the instruction
/// says, so that the layout computes it ([`has_na_x`]). Of the
/// instruction, not the program, so that a program with the same
/// instructions (`btsim::nonutf`) reads the same with no lemma. VS-vlb:
/// and every lookbehind no condition's with more than one length, atomic
/// or not ([`vlb_inst`]), so that a program with a `spec_vlb::look_v_at`
/// one is laid out with verbs too.
pub(crate) open spec fn na_inst(inst: Inst) -> bool {
    ||| inst matches Inst::LookStart { look, cond_no, .. } && cond_no is None && !look.atomic && !look.negated
    ||| vlb_inst(inst)
}

/// `inst` is a lookbehind's `LookStart`, no condition's, whose body has
/// more than one length (VS-vlb): a superset of `spec_vlb::look_v_at`'s.
pub(crate) open spec fn vlb_inst(inst: Inst) -> bool {
    inst matches Inst::LookStart { look, cond_no, .. } && cond_no is None && (look.kind matches LookKind::Behind {
        min,
        max,
    } && min < max)
}

/// `prog` has no [`na_inst`] lookaround (VS-napl-cs, #1841):
/// `spec::plain`'s conjunct, so that a program with a non-atomic
/// lookaround is laid out with verbs and its native answers are stated
/// over `spec::vm_run_cv`, through `spec::vm_run_cs`'s arm, while
/// `spec::vm_run_c` needs none ([`lemma_no_na`] gives [`no_napl`]).
pub(crate) open spec fn no_na<U>(prog: Program<U>) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() ==> !na_inst(#[trigger] prog.insts@[k])
}

/// Whether `p` has an [`na_inst`] lookaround: [`no_na`], computed, as
/// `spec_nl::has_nl_x` computes `spec::no_nl`.
pub(crate) fn has_na_x<U>(p: &super::prog::Program<U>) -> (r: bool)
    ensures
        r == !no_na(*p),
{
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            forall|j: int| 0 <= j < k ==> !na_inst(#[trigger] p.insts@[j]),
        decreases p.insts@.len() - k,
    {
        let na = match &p.insts[k] {
            super::prog::Inst::LookStart { look, cond_no: None, .. } => !look.atomic && !look.negated || match look.kind {
                super::prog::LookKind::Behind { min, max } => min < max,
                _ => false,
            },
            _ => false,
        };
        if na {
            return true;
        }
        k += 1;
    }
    false
}

/// [`no_na`] gives [`no_napl`]: a [`look_n_at`] lookaround is an
/// [`na_inst`] one.
pub(crate) proof fn lemma_no_na<U>(prog: Program<U>)
    requires
        no_na(prog),
    ensures
        no_napl(prog),
{
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !#[trigger] look_n_at(prog, k) && !super::spec_vlb::look_v_at(prog, k) by {
        assert(!na_inst(prog.insts@[k]));
    }
}

/// The programs whose non-atomic lookarounds `spec::vm_run_cs` runs as
/// `spec::vm_run_cv` does (VS-napl-cs, #1841): one with none
/// ([`no_napl`]), or one whose verbs' boundaries need no context map
/// (`spec::rv_verbs`), which `spec::vm_run_cs` takes [`napl_step`] in,
/// and every [`napl_prog`] program is (BT-napl-verb, #1886). The `cs`
/// family's alternative premise: a [`look_n_at`] lookaround's mark and a
/// closed marker are no context's (`spec::stack_ctx`), so the run over
/// them is related to `spec::vm_run_cv` with no context map
/// (`spec::lemma_run_cs_nv`).
pub(crate) open spec fn napl_cs<U>(prog: Program<U>) -> bool {
    (no_napl(prog) || super::spec::rv_verbs(prog)) && super::spec_scs::no_scs(prog)
}

/// The programs whose [`look_n_at`] lookarounds `spec::specified_cv`
/// admits (VS-napl): ones with one, that the VM's witness invariant
/// covers (`witness::wt_prog`), whose `MatchState::open_look` names the
/// innermost open non-atomic lookaround, which is how a `LookEnd` finds
/// one's frame (`assert::open_non_atomic`); with no recursion, no
/// assertion condition and (VS-napl-acc, #2166) no `(*ACCEPT)` outside a
/// lone non-atomic body ([`acc_n`]), and (BT-napl-verb, #1886)
/// only the unnamed verbs `spec::rv_verbs` admits, which no lookaround's
/// mark stops ([`lemma_napl_boundary`]): a verb backtracked onto ends the
/// attempt; and (#2137) no negative `spec::look_g_at` lookaround
/// ([`pos_look_g`]): a positive one may be beside them. Opaque, so that
/// the contexts that carry a stack's marks do not unfold it.
#[verifier::opaque]
pub(crate) open spec fn napl_prog<U>(prog: Program<U>) -> bool {
    &&& !no_look_n(prog)
    &&& super::spec_vlb::no_vlb(prog)
    &&& wt_prog(&prog)
    &&& no_recurse(prog)
    &&& no_look_c(prog)
    &&& rv_verbs(prog)
    &&& acc_n(prog)
    &&& pos_look_g(prog)
}

/// `prog` has no `spec::look_g_at` lookaround, an atomic or negative one
/// the state model runs as a group (VS-napl): `spec_scs::scs_prog`'s
/// conjunct. A [`napl_prog`] program asks [`pos_look_g`] instead (#2137).
pub(crate) open spec fn no_look_g<U>(prog: Program<U>) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() ==> !#[trigger] look_g_at(prog, k)
}

/// Every `spec::look_g_at` lookaround of `prog` is positive (#2137): an
/// atomic positive group lookaround may sit beside a [`napl_prog`]
/// program's non-atomic ones. Its `LookEnd` ends it as [`napl_step`]'s
/// `look_g_at` branch says, over any closed marker above its mark
/// ([`top_open`]); the VM's `assert::find_open` skips a closed frame's
/// span in one step. A negative one, whose end backtracks, is left out.
pub(crate) open spec fn pos_look_g<U>(prog: Program<U>) -> bool {
    forall|k: int|
        0 <= k < prog.insts@.len() && #[trigger] look_g_at(prog, k) ==> !prog.insts@[k]->look.negated
}

/// What [`napl_prog`] says.
pub(crate) proof fn lemma_napl_prog<U>(prog: Program<U>)
    requires
        napl_prog(prog),
    ensures
        !no_napl(prog),
        !no_look_n(prog),
        super::spec_vlb::no_vlb(prog),
        wt_prog(&prog),
        no_recurse(prog),
        no_look_c(prog),
        rv_verbs(prog),
        acc_n(prog),
        pos_look_g(prog),
{
    reveal(napl_prog);
}

/// A program with no [`look_n_at`] lookaround is no [`napl_prog`] one.
pub(crate) proof fn lemma_no_napl_prog<U>(prog: Program<U>)
    requires
        no_napl(prog),
    ensures
        !napl_prog(prog),
{
    reveal(napl_prog);
}

/// BT-napl-u part c (#2365): in UTF mode, every lookbehind of `prog` is
/// no condition's, and either a [`look_n_at`] one (of one length of at
/// most `btlookn::LOOKN_MAX` characters, `spec_lbu::behind_ok`: N-lb-0
/// and N-lb-w, #2402) or no [`na_inst`] one (so atomic or negative, with one
/// length) and one the state model runs in this mode, a one-step one
/// (`spec::look1_at`) or a `spec::look_g_at` one. True outside UTF mode.
/// Under it [`look_n_at`], `spec::look_g_at`, `spec::look_c_at` and
/// `spec_vlb::look_v_at` read alike in both modes ([`lemma_napl_u_same`]),
/// so a [`napl_prog`] program's `btsim::nonutf` one is one too
/// ([`lemma_napl_u_nonutf`]). Opaque, as `btsim::bt_code_u` carries it
/// and its quantifier triggers on every instruction a proof reads.
#[verifier::opaque]
pub(crate) open spec fn napl_u<U>(prog: Program<U>) -> bool {
    prog.utf ==> forall|k: int|
        0 <= k < prog.insts@.len() && (#[trigger] prog.insts@[k] matches Inst::LookStart { look, .. }
            && look.kind is Behind) ==> prog.insts@[k]->cond_no is None && (look_n_at(prog, k) || !na_inst(
            prog.insts@[k],
        ) && (look1_at(prog, k) || look_g_at(prog, k)))
}

/// Under [`napl_u`], the lookarounds the state model runs at `k` are the
/// same in `p` and in a program `q` with its instructions outside UTF
/// mode.
pub(crate) proof fn lemma_napl_u_same<U>(p: Program<U>, q: Program<U>, k: int)
    requires
        p.insts == q.insts,
        napl_u(p),
        !q.utf,
    ensures
        look_n_at(p, k) == look_n_at(q, k),
        look_g_at(p, k) == look_g_at(q, k),
        look1_at(p, k) == look1_at(q, k),
        super::spec::look_c_at(p, k) == super::spec::look_c_at(q, k),
        super::spec_vlb::look_v_at(p, k) == super::spec_vlb::look_v_at(q, k),
{
    reveal(super::spec_lbu::behind_ok);
    reveal(napl_u);
    assert(p.insts@ == q.insts@);
    if p.utf && 0 <= k < p.insts@.len() {
        if let Inst::LookStart { look, .. } = p.insts@[k] {
            if look.kind is Behind {
                assert(p.insts@[k]->cond_no is None && (look_n_at(p, k) || !na_inst(p.insts@[k]) && (look1_at(p, k)
                    || look_g_at(p, k))));
            }
        }
    }
}

/// A [`napl_prog`] program that meets [`napl_u`] is one outside UTF mode
/// too (BT-napl-u part c): the rest of [`napl_prog`] reads the
/// instructions only. Of any `q` with `p`'s instructions outside UTF mode
/// (`btsim::nonutf(p)` is one).
pub(crate) proof fn lemma_napl_u_nonutf<U>(p: Program<U>, q: Program<U>)
    requires
        napl_prog(p),
        napl_u(p),
        p.insts == q.insts,
        !q.utf,
    ensures
        napl_prog(q),
        napl_u(q),
{
    reveal(napl_u);
    lemma_napl_prog(p);
    assert(q.insts@ == p.insts@);
    let k0 = choose|k: int| 0 <= k < p.insts@.len() && #[trigger] look_n_at(p, k);
    lemma_napl_u_same(p, q, k0);
    assert(!no_look_n(q));
    assert forall|k: int| 0 <= k < q.insts@.len() implies !#[trigger] super::spec_vlb::look_v_at(q, k) by {
        lemma_napl_u_same(p, q, k);
    }
    assert(super::spec_vlb::no_vlb(q));
    reveal(wt_prog);
    assert forall|s: int, k: int| #[trigger] super::witness::in_body(&q, s, k) == super::witness::in_body(&p, s, k) by {
    }
    assert forall|k: int, t: int| #[trigger] super::witness::succ(&q, k, t) == super::witness::succ(&p, k, t) by {
    }
    assert(super::witness::bodies_closed(&q));
    assert(wt_prog(&q));
    assert(no_recurse(q));
    assert forall|k: int| 0 <= k < q.insts@.len() implies !#[trigger] super::spec::look_c_at(q, k) by {
        lemma_napl_u_same(p, q, k);
    }
    assert(no_look_c(q));
    assert forall|k: int| 0 <= k < q.insts@.len() && #[trigger] super::spec::verb_kind(q, k) is Some implies super::spec::rv_verb(
        q,
        k,
    ) by {
        assert(super::spec::verb_kind(q, k) == super::spec::verb_kind(p, k));
        assert(super::spec::rv_verb(p, k));
        assert(super::spec::rv_free(q, k) == super::spec::rv_free(p, k));
        assert forall|j: int| 0 <= j < q.insts@.len() implies #[trigger] super::spec::verb_kind(q, j)
            == super::spec::verb_kind(p, j) by {}
        assert(super::spec::rv_then(q, k) == super::spec::rv_then(p, k));
    }
    assert(rv_verbs(q));
    assert forall|k: int| #[trigger] super::spec::accept_at(q, k) implies acc_n_at(q, k) by {
        assert(super::spec::accept_at(p, k));
        assert(acc_n_at(p, k));
        let s0 = choose|s: int| #[trigger] super::spec::look_encl(p, s, k);
        assert(super::spec::look_encl(q, s0, k));
        assert forall|s: int| #[trigger] super::spec::look_encl(q, s, k) implies look_n_at(q, s) && lone_body(q, s) by {
            assert(super::spec::look_encl(p, s, k));
            lemma_napl_u_same(p, q, s);
        }
    }
    assert(acc_n(q));
    assert forall|k: int| 0 <= k < q.insts@.len() && #[trigger] look_g_at(q, k) implies !q.insts@[k]->look.negated by {
        lemma_napl_u_same(p, q, k);
    }
    assert(pos_look_g(q));
    reveal(napl_prog);
}

/// A verb of a [`napl_prog`] program has no boundary over any stack
/// (BT-napl-verb, #1886): it is one `spec::rv_verb` admits, outside
/// every negative lookaround and assertion condition (a `(*THEN)`
/// outside every lookaround, with no `ThenBranch` marker), in a program
/// with no recursion; a closed marker's instruction is -1, so its
/// lookaround encloses nothing (`spec::look_encl`). Backtracking onto it
/// ends the attempt with its outcome (`spec::verb_end`), in the VM, the
/// state model and native code alike.
pub(crate) proof fn lemma_napl_boundary<U>(prog: Program<U>, stack: Seq<ChoiceC>, pc: int, ends: nat)
    requires
        napl_prog(prog),
        super::spec::verb_kind(prog, pc) is Some,
        0 <= pc < prog.insts@.len(),
    ensures
        super::spec::verb_boundary(
            prog,
            stack,
            super::spec::verb_kind(prog, pc) == Some(super::spec::VerbKind::Then),
            pc,
            ends,
        ) == -1,
{
    reveal(napl_prog);
    assert(super::spec::rv_verb(prog, pc));
    super::spec::lemma_rec_open_nr(prog, stack, 0);
    if super::spec::verb_kind(prog, pc) == Some(super::spec::VerbKind::Then) {
        super::spec::lemma_rv_vb_then(prog, stack, pc, ends, 1);
    } else {
        super::spec::lemma_rv_vb(prog, stack, pc, ends, 1);
    }
}

/// A `(*ACCEPT)` (`spec::accept_at`) at `pc` of a [`napl_prog`] program
/// (VS-napl-acc, #2166) is an [`acc_n_at`] one: some lookaround encloses
/// it, and every one that does is a [`look_n_at`] one, no
/// `spec::look_gc_at` one and no one-step one ([`lemma_acc_n_encl`]).
pub(crate) proof fn lemma_napl_not_at<U>(prog: Program<U>, pc: int)
    requires
        super::spec::accept_at(prog, pc),
    ensures
        napl_prog(prog) ==> acc_n_at(prog, pc),
        napl_prog(prog) ==> exists|s: int| #[trigger] super::spec::look_encl(prog, s, pc),
        napl_prog(prog) ==> forall|s: int|
            #[trigger] super::spec::look_encl(prog, s, pc) ==> look_n_at(prog, s) && !super::spec::look_gc_at(prog, s)
                && !look1_at(prog, s),
{
    reveal(napl_prog);
    if napl_prog(prog) {
        lemma_acc_n_encl(prog, pc);
    }
}

/// A program with an assertion condition (`spec::look_c_at`) at `pc` is
/// no [`napl_prog`] one.
pub(crate) proof fn lemma_napl_not_c<U>(prog: Program<U>, pc: int)
    requires
        super::spec::look_c_at(prog, pc),
    ensures
        !napl_prog(prog),
{
    reveal(napl_prog);
}

/// A [`look_n_at`] lookaround `spec::specified_cv` admits (VS-napl): one
/// of a [`napl_prog`] program.
pub(crate) open spec fn look_n_inst<U>(prog: Program<U>, i: int) -> bool {
    &&& look_n_at(prog, i)
    &&& napl_prog(prog)
}

/// No [`look_n_at`] lookaround is a `spec::look_g_at` one, a one-step one
/// or a condition's.
pub(crate) proof fn lemma_look_n_apart<U>(prog: Program<U>, pc: int)
    requires
        look_n_at(prog, pc),
    ensures
        !look_g_at(prog, pc),
        !look1_at(prog, pc),
        !super::spec::look_c_at(prog, pc),
        !super::spec::look_gc_at(prog, pc),
        prog.insts@[pc] is LookStart,
{
}

/// A lookaround's mark at `x` that is a [`look_n_at`] lookaround's or a
/// closed marker ([`closed_mark`], at instruction -1), in a [`napl_prog`]
/// program (VS-napl): what `spec::mark_ok` asks of such a mark besides a
/// `spec::look_gc_at` one's.
pub(crate) open spec fn napl_mark<U>(prog: Program<U>, x: Config) -> bool {
    &&& napl_prog(prog)
    &&& look_n_at(prog, x.pc) || x.pc == -1
}

/// A look frame at the `LookStart` `pc` with `aux` that is a
/// [`look_n_at`] lookaround's or a closed frame (`aux` 1), in a
/// [`napl_prog`] program (VS-napl): what `assert::frames_g` asks of such a
/// frame besides a `spec::look_gc_at` one's, as [`napl_mark`] asks of
/// its snapshot.
pub(crate) open spec fn napl_frame<U>(prog: Program<U>, pc: int, aux: usize) -> bool {
    &&& napl_prog(prog)
    // VS-scs: an open frame (`aux` 0), as a restore frame's `aux` is
    // none of these; VS-vlb part 2: nor is a retry frame's.
    &&& (look_n_at(prog, pc) && aux == 0) || aux == 1
}

// ---- The closed marker ----

/// The marker a non-atomic lookaround's `LookEnd` pushes from `c` over
/// its body's choice points (VS-napl), the lookaround's own mark at index
/// `i` below it: a lookaround's mark at instruction -1 holding `c`'s
/// state, as `assert::reclose`'s closed frame holds the trail mark where
/// it was pushed, with `i` as its position, as the frame's `pos` is its
/// open frame's index.
pub(crate) open spec fn closed_mark(c: Config, i: int) -> ChoiceC {
    ChoiceC::Mark(moved(c, -1, i), MarkKind::Look)
}

/// `ch` is a closed marker ([`closed_mark`]).
pub(crate) open spec fn is_closed(ch: ChoiceC) -> bool {
    ch matches ChoiceC::Mark(x, k) && k is Look && x.pc == -1
}

/// The top of `stack` is a closed marker whose lookaround's mark is below
/// it, as `witness::closes` says of a closed frame.
pub(crate) open spec fn closes_c(stack: Seq<ChoiceC>) -> bool {
    &&& stack.len() > 0
    &&& is_closed(stack.last())
    &&& 0 <= snap(stack.last()).pos < stack.len() - 1
}

/// The index of the topmost mark of `stack` that a group's end finds
/// (VS-napl), as `assert::find_open` scans for its frame: [`top_mark`]'s,
/// but a closed marker whose lookaround's mark is below it skips every
/// choice point down to and including that mark ([`closes_c`]), and any
/// other closed marker is passed over; -1 when there is none.
pub(crate) open spec fn top_open(stack: Seq<ChoiceC>, look: bool) -> int
    decreases stack.len(),
{
    if stack.len() == 0 {
        -1
    } else if closes_c(stack) {
        top_open(stack.subrange(0, snap(stack.last()).pos), look)
    } else if passed(stack.last(), look) || is_closed(stack.last()) {
        top_open(stack.drop_last(), look)
    } else {
        stack.len() - 1
    }
}

/// What [`top_open`] finds: -1, or the index of a mark [`top_mark`] does
/// not pass over that is no closed marker.
pub(crate) proof fn lemma_top_open(stack: Seq<ChoiceC>, look: bool)
    ensures
        -1 <= top_open(stack, look) < stack.len(),
        top_open(stack, look) >= 0 ==> stack[top_open(stack, look)] is Mark && !passed(stack[top_open(stack, look)], look)
            && !is_closed(stack[top_open(stack, look)]),
        top_open(stack, look) <= top_mark(stack, look),
    decreases stack.len(),
{
    super::spec::lemma_top_mark(stack, look);
    if stack.len() > 0 {
        let n = stack.len() - 1;
        assert(stack.last() == stack[n]);
        if closes_c(stack) {
            let q = snap(stack.last()).pos;
            let s = stack.subrange(0, q);
            lemma_top_open(s, look);
            let t = top_open(s, look);
            if t >= 0 {
                assert(s[t] == stack[t]);
            }
        } else if passed(stack.last(), look) || is_closed(stack.last()) {
            let d = stack.drop_last();
            lemma_top_open(d, look);
            super::spec::lemma_top_mark(d, look);
            let t = top_open(d, look);
            if t >= 0 {
                assert(d[t] == stack[t]);
            }
        }
    }
}

/// With no closed marker above [`top_mark`]'s mark, which is none,
/// [`top_open`] finds that mark: a stack whose group's end meets no
/// closed marker first is read as before (VS-napl).
pub(crate) proof fn lemma_top_open_mark(stack: Seq<ChoiceC>, look: bool)
    requires
        0 <= top_mark(stack, look),
        !is_closed(stack[top_mark(stack, look)]),
    ensures
        top_open(stack, look) == top_mark(stack, look),
    decreases stack.len(),
{
    super::spec::lemma_top_mark(stack, look);
    let n = stack.len() - 1;
    assert(stack.last() == stack[n]);
    let t = top_mark(stack, look);
    if t < n {
        // The top is passed over, so it is no closed marker.
        assert(passed(stack[n], look));
        assert(!is_closed(stack[n])) by {
            if is_closed(stack[n]) {
                assert(!passed(stack[n], look));
            }
        }
        let d = stack.drop_last();
        assert(top_mark(stack, look) == top_mark(d, look));
        assert(d[t] == stack[t]);
        lemma_top_open_mark(d, look);
    } else {
        assert(!passed(stack[n], look));
        assert(!closes_c(stack));
    }
}

/// [`top_mark`] stops at a closed marker or at [`top_open`]'s mark: where
/// it does not stop at a closed marker, the two agree.
pub(crate) proof fn lemma_top_open_or(stack: Seq<ChoiceC>, look: bool)
    ensures
        top_open(stack, look) >= 0 ==> 0 <= top_mark(stack, look) && (top_mark(stack, look) == top_open(stack, look)
            || is_closed(stack[top_mark(stack, look)])),
{
    lemma_top_open(stack, look);
    super::spec::lemma_top_mark(stack, look);
    let t = top_mark(stack, look);
    if top_open(stack, look) >= 0 && !is_closed(stack[t]) {
        lemma_top_open_mark(stack, look);
    }
}

/// [`top_open`] of a stack with a choice point pushed that is no mark, or
/// a mark passed over that is no closed marker, is the stack's.
pub(crate) proof fn lemma_top_open_push(stack: Seq<ChoiceC>, ch: ChoiceC, look: bool)
    requires
        passed(ch, look),
    ensures
        top_open(stack.push(ch), look) == top_open(stack, look),
{
    let s = stack.push(ch);
    assert(s.last() == ch);
    assert(s.drop_last() =~= stack);
    assert(!is_closed(ch));
}

/// [`top_open`] of a stack with a closed marker pushed over the mark at
/// `i` is that of the stack below `i`.
pub(crate) proof fn lemma_top_open_closed(stack: Seq<ChoiceC>, c: Config, i: int, look: bool)
    requires
        0 <= i < stack.len(),
    ensures
        top_open(stack.push(closed_mark(c, i)), look) == top_open(stack.subrange(0, i), look),
{
    let s = stack.push(closed_mark(c, i));
    assert(s.last() == closed_mark(c, i));
    assert(snap(s.last()).pos == i);
    assert(closes_c(s));
    assert(s.subrange(0, i) =~= stack.subrange(0, i));
}

/// [`top_open`] of a stack with a mark that is no closed marker and is
/// not passed over pushed is the mark's index.
pub(crate) proof fn lemma_top_open_mark_push(stack: Seq<ChoiceC>, ch: ChoiceC, look: bool)
    requires
        ch is Mark,
        !passed(ch, look),
        !is_closed(ch),
    ensures
        top_open(stack.push(ch), look) == stack.len(),
{
    let s = stack.push(ch);
    assert(s.last() == ch);
}

// ---- The step ----

/// What the state model does for a non-atomic lookaround (VS-napl) from
/// `c` over `stack`, where `spec::group_step` and `spec::cond_step` are
/// `Stuck`:
///
/// - The `LookStart` of a [`look_n_at`] lookaround pushes a mark that
///   holds where it started and goes on into its body, as a positive
///   `spec::look_g_at` lookaround's does; a lookbehind first moves back
///   by its length, and with fewer units than that above the floor
///   backtracks.
/// - An `AtomicEnd` whose topmost mark is a closed marker cuts the stack
///   to below [`top_open`]'s mark, which must be an atomic group's.
/// - A `LookEnd` whose [`top_open`] mark is a [`look_n_at`]
///   lookaround's that it ends keeps the stack, pushes a closed marker
///   over it ([`closed_mark`]) and goes on past the `LookEnd` at the
///   mark's position with the state kept, as `assert::look_end` does
///   with `assert::reclose` and `assert::verdict`; one whose mark is a
///   `spec::look_g_at` lookaround's that it ends, with a closed marker
///   above it, ends it as `spec::group_step` does.
///
/// Opaque: the runs that meet none of these ([`no_napl`], with no closed
/// marker on the stack) take it as `Stuck` ([`lemma_napl_stuck`]).
#[verifier::opaque]
pub(crate) open spec fn napl_step<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>) -> GroupNext {
    match prog.insts@[c.pc] {
        Inst::LookStart { look, end, .. } => if look_n_at(prog, c.pc) {
            match look.kind {
                // N-lb-w (#2402): in UTF mode the walk back is by
                // characters, as a group lookbehind's.
                LookKind::Behind { max, .. } => if prog.utf && max > 0 {
                    super::spec_lbu::behind_u(prog, v, c, stack, max, false, end as int)
                } else if c.pos - v.floor >= max as int {
                    GroupNext::Go(moved(c, c.pc + 1, c.pos - max as int), stack.push(ChoiceC::Mark(c, MarkKind::Look)))
                } else {
                    GroupNext::Back(stack)
                },
                _ => GroupNext::Go(moved(c, c.pc + 1, c.pos), stack.push(ChoiceC::Mark(c, MarkKind::Look))),
            }
        } else {
            GroupNext::Stuck
        },
        Inst::AtomicEnd => {
            let t = top_open(stack, false);
            if 0 <= t < stack.len() && (stack[t] matches ChoiceC::Mark(_, k) && k is Atomic) {
                GroupNext::Go(moved(c, c.pc + 1, c.pos), stack.subrange(0, t))
            } else {
                GroupNext::Stuck
            }
        },
        Inst::LookEnd => {
            let t = top_open(stack, true);
            if 0 <= t < stack.len() {
                match stack[t] {
                    ChoiceC::Mark(m, _) => if look_n_at(prog, m.pc) && prog.insts@[m.pc]->end as int == c.pc {
                        GroupNext::Go(moved(c, c.pc + 1, m.pos), stack.push(closed_mark(c, t)))
                    } else if look_g_at(prog, m.pc) && prog.insts@[m.pc]->end as int == c.pc {
                        if mark_neg(prog, m, MarkKind::Look) {
                            GroupNext::Back(stack.subrange(0, t))
                        } else {
                            GroupNext::Go(moved(c, c.pc + 1, m.pos), stack.subrange(0, t))
                        }
                    } else {
                        GroupNext::Stuck
                    },
                    _ => GroupNext::Stuck,
                }
            } else {
                GroupNext::Stuck
            }
        },
        _ => GroupNext::Stuck,
    }
}

/// The fuel [`napl_step`] takes to go on from `c` (VS-napl): two for a
/// `LookStart`, whose open frame `assert::open` pushes with three trail
/// entries (the match start, the mark and `open_look`), one more than a
/// step's worth of memory (`Machine::step_charged_np`); one otherwise.
pub(crate) open spec fn napl_cost<U>(prog: Program<U>, c: Config) -> nat {
    if prog.insts@[c.pc] is LookStart {
        2
    } else {
        1
    }
}

/// `stack` holds no closed marker ([`is_closed`]): the stacks of a run
/// with no [`look_n_at`] lookaround.
pub(crate) open spec fn no_closed(stack: Seq<ChoiceC>) -> bool {
    forall|i: int| 0 <= i < stack.len() ==> !#[trigger] is_closed(stack[i])
}

/// [`no_closed`] holds of an empty stack, and is kept by a push of a
/// choice point that is no closed marker, by dropping the top and by
/// cutting the stack.
pub(crate) proof fn lemma_no_closed(stack: Seq<ChoiceC>)
    ensures
        no_closed(Seq::<ChoiceC>::empty()),
        no_closed(stack) && stack.len() > 0 ==> no_closed(stack.drop_last()),
        forall|i: int| 0 <= i <= stack.len() && #[trigger] no_closed(stack) ==> no_closed(stack.subrange(0, i)),
        forall|ch: ChoiceC| no_closed(stack) && !is_closed(ch) ==> #[trigger] no_closed(stack.push(ch)),
{
    if no_closed(stack) && stack.len() > 0 {
        assert forall|i: int| 0 <= i < stack.drop_last().len() implies !#[trigger] is_closed(stack.drop_last()[i]) by {
            assert(stack.drop_last()[i] == stack[i]);
        }
    }
    assert forall|i: int| 0 <= i <= stack.len() && #[trigger] no_closed(stack) implies no_closed(stack.subrange(0, i)) by {
        assert forall|k: int| 0 <= k < stack.subrange(0, i).len() implies !#[trigger] is_closed(stack.subrange(0, i)[k]) by {
            assert(stack.subrange(0, i)[k] == stack[k]);
        }
    }
    assert forall|ch: ChoiceC| no_closed(stack) && !is_closed(ch) implies #[trigger] no_closed(stack.push(ch)) by {
        assert forall|k: int| 0 <= k < stack.push(ch).len() implies !#[trigger] is_closed(stack.push(ch)[k]) by {
            if k < stack.len() {
                assert(stack.push(ch)[k] == stack[k]);
            }
        }
    }
}

/// Over a stack with no closed marker [`top_open`] is [`top_mark`].
pub(crate) proof fn lemma_top_open_none(stack: Seq<ChoiceC>, look: bool)
    requires
        no_closed(stack),
    ensures
        top_open(stack, look) == top_mark(stack, look),
{
    super::spec::lemma_top_mark(stack, look);
    lemma_top_open(stack, look);
    let t = top_mark(stack, look);
    if t >= 0 {
        lemma_top_open_mark(stack, look);
    } else {
        lemma_top_open_or(stack, look);
    }
}

/// [`napl_step`] is `Stuck` in a program with no [`look_n_at`]
/// lookaround over a stack with no closed marker: the runs the state
/// model ran before VS-napl.
pub(crate) proof fn lemma_napl_stuck<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>)
    requires
        no_napl(prog),
        no_closed(stack),
        0 <= c.pc < prog.insts@.len(),
        super::spec::group_step(prog, v, c, stack) is Stuck,
    ensures
        napl_step(prog, v, c, stack) is Stuck,
{
    reveal(napl_step);
    assert(!look_n_at(prog, c.pc));
    match prog.insts@[c.pc] {
        Inst::AtomicEnd => {
            lemma_top_open_none(stack, false);
        },
        Inst::LookEnd => {
            lemma_top_open_none(stack, true);
            let t = top_open(stack, true);
            super::spec::lemma_top_mark(stack, true);
            if 0 <= t < stack.len() {
                if let ChoiceC::Mark(m, _) = stack[t] {
                    if look_n_at(prog, m.pc) {
                        assert(!look_n_at(prog, m.pc));
                    }
                }
            }
        },
        _ => {},
    }
}

/// [`lemma_napl_stuck`] over a stack of `spec::stack_ctx`, whose marks are
/// [`marks_gc`] ones (#1838): such a stack has no closed marker. The `cs`
/// family's alternative premise (`spec::lemma_run_cs_group`).
pub(crate) proof fn lemma_napl_stuck_gc<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
)
    requires
        no_napl(prog),
        super::spec::stack_ctx(prog, ctx, stack),
        0 <= c.pc < prog.insts@.len(),
    ensures
        super::spec::group_step(prog, v, c, stack) is Stuck ==> napl_step(prog, v, c, stack) is Stuck,
{
    super::spec::lemma_stack_ctx_at(prog, ctx, stack, -1);
    assert forall|i: int| 0 <= i < stack.len() implies !#[trigger] is_closed(stack[i]) by {
        assert(mark_gc(prog, stack[i]));
    }
    if super::spec::group_step(prog, v, c, stack) is Stuck {
        lemma_napl_stuck(prog, v, c, stack);
    }
}

/// [`lemma_napl_stuck`] over a stack of `spec::no_verb_stack`, which holds
/// no closed marker, in a program with no [`na_inst`] lookaround
/// (VS-napl-cs, #1841): `spec::lemma_run_cs_c`'s premise, from
/// `spec::plain`.
pub(crate) proof fn lemma_napl_stuck_c<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>)
    requires
        no_na(prog),
        super::spec::no_verb_stack(stack),
        0 <= c.pc < prog.insts@.len(),
        super::spec::group_step(prog, v, c, stack) is Stuck,
    ensures
        napl_step(prog, v, c, stack) is Stuck,
{
    lemma_no_na(prog);
    assert forall|i: int| 0 <= i < stack.len() implies !#[trigger] is_closed(stack[i]) by {
        assert(!(stack[i] is Verb));
    }
    lemma_napl_stuck(prog, v, c, stack);
}

/// [`napl_step`] is `Stuck` at an instruction that is no `LookStart`,
/// `LookEnd` or `AtomicEnd` (VS-napl-cs, #1841): where `spec::vm_run_cs`
/// reaches its last case at such an instruction (a `\X`), it answers
/// nothing, as before.
pub(crate) proof fn lemma_napl_other<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>)
    ensures
        !(prog.insts@[c.pc] is LookStart || prog.insts@[c.pc] is LookEnd || prog.insts@[c.pc] is AtomicEnd) ==> napl_step(
            prog,
            v,
            c,
            stack,
        ) is Stuck,
        // VS-vlb: and so is a variable-length lookbehind's.
        !(prog.insts@[c.pc] is LookStart || prog.insts@[c.pc] is LookEnd) ==> super::spec_vlb::vlb_step(prog, v, c, stack) is Stuck,
{
    reveal(napl_step);
    reveal(super::spec_vlb::vlb_step);
}

/// `spec::vm_run_cs` at a group's start or end that neither
/// `spec::group_step` nor `spec::cond_step` takes, in a program whose
/// verbs need no context map (`spec::rv_verbs`, every [`napl_prog`] one):
/// [`napl_step`]'s, for its cost in fuel ([`napl_cost`]), as
/// [`lemma_run_cv_napl`] says of `spec::vm_run_cv` (VS-napl-cs, #1841).
/// The step native code takes for a non-atomic lookaround (BT-napl).
pub(crate) proof fn lemma_run_cs_napl<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    k: nat,
)
    requires
        super::spec::rv_verbs(prog),
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] is LookStart || prog.insts@[c.pc] is LookEnd || prog.insts@[c.pc] is AtomicEnd,
        !look1_at(prog, c.pc),
        super::spec::group_step(prog, v, c, stack) is Stuck,
        super::spec::cond_step(prog, v, c, stack) is Stuck,
    ensures
        super::spec::vm_run_cs(prog, ctx, v, c, stack, k + napl_cost(prog, c)) == match napl_step(prog, v, c, stack) {
            GroupNext::Go(n, st) => super::spec::vm_run_cs(prog, ctx, v, n, st, k),
            GroupNext::Back(st) => super::spec::vm_back_cs(prog, ctx, v, st, k),
            // VS-vlb: a variable-length lookbehind's step, for its cost;
            // BT-scs: where none steps, a scan_substring's.
            GroupNext::Stuck => if super::spec_vlb::vlb_step(prog, v, c, stack) is Stuck {
                super::spec_scs::scs_run_cs(prog, ctx, v, c, stack, k + napl_cost(prog, c))
            } else if k + napl_cost(prog, c) >= super::spec_vlb::vlb_cost(prog, c, stack) {
                match super::spec_vlb::vlb_step(prog, v, c, stack) {
                    GroupNext::Go(n, st) => super::spec::vm_run_cs(prog, ctx, v, n, st, (k + napl_cost(prog, c) - super::spec_vlb::vlb_cost(prog, c, stack)) as nat),
                    GroupNext::Back(st) => super::spec::vm_back_cs(prog, ctx, v, st, (k + napl_cost(prog, c) - super::spec_vlb::vlb_cost(prog, c, stack)) as nat),
                    GroupNext::Stuck => None,
                }
            } else {
                None
            },
        },
{
    reveal_with_fuel(super::spec::vm_run_cs, 1);
    assert(super::spec::verb_kind(prog, c.pc) is None);
    assert(!super::spec::accept_at(prog, c.pc));
    assert(!super::spec::local_item(prog.insts@[c.pc]));
    assert(!super::spec::state_inst(prog.insts@[c.pc]));
}

/// [`napl_step`] is `Stuck` in a program with no group
/// (`spec::no_group`, which has no [`look_n_at`] lookaround either) over
/// any stack: a closed marker's lookaround's mark is a [`look_n_at`] or
/// `spec::look_g_at` lookaround's.
pub(crate) proof fn lemma_napl_no_group<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>)
    requires
        super::spec::no_group(prog),
        0 <= c.pc < prog.insts@.len(),
    ensures
        napl_step(prog, v, c, stack) is Stuck,
{
    reveal(napl_step);
    assert(!(prog.insts@[c.pc] is AtomicEnd));
    assert(!look_n_at(prog, c.pc));
    if prog.insts@[c.pc] is LookEnd {
        let t = top_open(stack, true);
        lemma_top_open(stack, true);
        if 0 <= t < stack.len() {
            if let ChoiceC::Mark(m, _) = stack[t] {
                if look_n_at(prog, m.pc) || look_g_at(prog, m.pc) {
                    assert(!(prog.insts@[m.pc] is AtomicStart));
                    assert(!look_n_at(prog, m.pc) && !look_g_at(prog, m.pc));
                }
            }
        }
    }
}


// ---- The VM's frames ----

/// The index of the topmost group's frame of `s` that a group's end finds
/// (VS-napl), as `assert::find_open` scans for it: a closed frame whose
/// open frame is below it (`witness::closes`) skips every frame down to
/// and including that open frame, frames `spec::frame_passed` names and
/// any other closed frame are passed over; -1 when there is none. Over a
/// stack's snapshots it is [`top_open`] ([`lemma_fr_top_snaps`]).
pub(crate) open spec fn fr_top(s: Seq<Frame>, look: bool) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        -1
    } else if closes(s) {
        fr_top(s.subrange(0, closed_to(s.last())), look)
    } else if frame_passed(s.last(), look) || closed_look(s.last()) {
        fr_top(s.drop_last(), look)
    } else {
        s.len() - 1
    }
}

/// What [`fr_top`] finds: -1, or the index of a group's frame that is not
/// passed over and is no closed frame.
pub(crate) proof fn lemma_fr_top(s: Seq<Frame>, look: bool)
    ensures
        -1 <= fr_top(s, look) < s.len(),
        fr_top(s, look) >= 0 ==> s[fr_top(s, look)] is Group && !frame_passed(s[fr_top(s, look)], look) && !closed_look(
            s[fr_top(s, look)],
        ),
    decreases s.len(),
{
    if s.len() > 0 {
        let n = s.len() - 1;
        assert(s.last() == s[n]);
        if closes(s) {
            let q = closed_to(s.last());
            let d = s.subrange(0, q);
            lemma_fr_top(d, look);
            let t = fr_top(d, look);
            if t >= 0 {
                assert(d[t] == s[t]);
            }
        } else if frame_passed(s.last(), look) || closed_look(s.last()) {
            let d = s.drop_last();
            lemma_fr_top(d, look);
            let t = fr_top(d, look);
            if t >= 0 {
                assert(d[t] == s[t]);
            }
        } else {
            assert(s[n] is Group);
        }
    }
}

/// The closed spans of `s` nest (VS-napl-acc, #2166): each closed frame
/// `j` closes an open frame below it ([`closed_to`]), and every closed
/// frame between the two closes a frame above that one. The stack
/// invariant the run keeps for `(*ACCEPT)` in a non-atomic body, a
/// conjunct of the VM's witness invariant (`witness::stack_wt`).
pub(crate) open spec fn spans_ok(s: Seq<Frame>) -> bool {
    forall|j: int|
        0 <= j < s.len() && #[trigger] closed_look(s[j]) ==> {
            &&& 0 <= closed_to(s[j]) < j
            &&& open_look(s[closed_to(s[j])])
            &&& forall|k: int| closed_to(s[j]) < k < j && #[trigger] closed_look(s[k]) ==> closed_to(s[j]) < closed_to(s[k])
        }
}

/// What a frame `f` pushed on `st` asks for [`spans_ok`] to hold after
/// (VS-napl-acc): a closed frame closes an open frame of `st`, and every
/// closed frame above that one closes a frame above it.
pub(crate) open spec fn spans_push(st: Seq<Frame>, f: Frame) -> bool {
    closed_look(f) ==> spans_closed(st, closed_to(f))
}

/// [`spans_push`] of a closed frame that closes frame `q`, opaque, so
/// that the pushes of other frames do not carry it.
#[verifier::opaque]
pub(crate) open spec fn spans_closed(st: Seq<Frame>, q: int) -> bool {
    &&& 0 <= q < st.len()
    &&& open_look(st[q])
    &&& forall|k: int| q < k < st.len() && #[trigger] closed_look(st[k]) ==> q < closed_to(st[k])
}

/// A push [`spans_push`] admits keeps [`spans_ok`].
pub(crate) proof fn lemma_spans_push(st: Seq<Frame>, f: Frame)
    requires
        spans_ok(st),
        spans_push(st, f),
    ensures
        spans_ok(st.push(f)),
{
    reveal(spans_closed);
    let s2 = st.push(f);
    assert forall|j: int| 0 <= j < s2.len() && #[trigger] closed_look(s2[j]) implies {
        &&& 0 <= closed_to(s2[j]) < j
        &&& open_look(s2[closed_to(s2[j])])
        &&& forall|k: int| closed_to(s2[j]) < k < j && #[trigger] closed_look(s2[k]) ==> closed_to(s2[j]) < closed_to(s2[k])
    } by {
        if j < st.len() {
            assert(s2[j] == st[j]);
            assert(closed_look(st[j]));
            assert(s2[closed_to(st[j])] == st[closed_to(st[j])]);
            assert forall|k: int| closed_to(s2[j]) < k < j && #[trigger] closed_look(s2[k]) implies closed_to(s2[j]) < closed_to(s2[k]) by {
                assert(s2[k] == st[k]);
            }
        } else {
            assert(s2[j] == f);
            assert(s2[closed_to(f)] == st[closed_to(f)]);
            assert forall|k: int| closed_to(s2[j]) < k < j && #[trigger] closed_look(s2[k]) implies closed_to(s2[j]) < closed_to(s2[k]) by {
                assert(s2[k] == st[k]);
            }
        }
    }
}

/// The top frame of a stack whose closed spans nest can be pushed back
/// ([`spans_push`]).
pub(crate) proof fn lemma_spans_pop(st: Seq<Frame>)
    requires
        spans_ok(st),
        st.len() > 0,
    ensures
        spans_push(st.drop_last(), st.last()),
{
    reveal(spans_closed);
    let n = st.len() - 1;
    let d = st.drop_last();
    assert(st.last() == st[n]);
    if closed_look(st[n]) {
        assert(d[closed_to(st[n])] == st[closed_to(st[n])]);
        assert forall|k: int| closed_to(st.last()) < k < d.len() && #[trigger] closed_look(d[k]) implies closed_to(st.last()) < closed_to(d[k]) by {
            assert(d[k] == st[k]);
        }
    }
}

/// A prefix of a stack whose closed spans nest has nesting closed spans.
pub(crate) proof fn lemma_spans_prefix(st: Seq<Frame>, n: int)
    requires
        spans_ok(st),
        0 <= n <= st.len(),
    ensures
        spans_ok(st.subrange(0, n)),
{
    let d = st.subrange(0, n);
    assert forall|j: int| 0 <= j < d.len() && #[trigger] closed_look(d[j]) implies {
        &&& 0 <= closed_to(d[j]) < j
        &&& open_look(d[closed_to(d[j])])
        &&& forall|k: int| closed_to(d[j]) < k < j && #[trigger] closed_look(d[k]) ==> closed_to(d[j]) < closed_to(d[k])
    } by {
        assert(d[j] == st[j]);
        assert(closed_look(st[j]));
        assert(d[closed_to(st[j])] == st[closed_to(st[j])]);
        assert forall|k: int| closed_to(d[j]) < k < j && #[trigger] closed_look(d[k]) implies closed_to(d[j]) < closed_to(d[k]) by {
            assert(d[k] == st[k]);
        }
    }
}

/// Replacing the top frame by one that is no closed frame keeps
/// [`spans_ok`]: no closed frame below names the top one.
pub(crate) proof fn lemma_spans_update(st: Seq<Frame>, i: int, f: Frame)
    requires
        spans_ok(st),
        i == st.len() - 1,
        0 <= i,
        !closed_look(f),
    ensures
        spans_ok(st.update(i, f)),
{
    let s2 = st.update(i, f);
    assert forall|j: int| 0 <= j < s2.len() && #[trigger] closed_look(s2[j]) implies {
        &&& 0 <= closed_to(s2[j]) < j
        &&& open_look(s2[closed_to(s2[j])])
        &&& forall|k: int| closed_to(s2[j]) < k < j && #[trigger] closed_look(s2[k]) ==> closed_to(s2[j]) < closed_to(s2[k])
    } by {
        assert(j != i);
        assert(s2[j] == st[j]);
        assert(closed_look(st[j]));
        assert(s2[closed_to(st[j])] == st[closed_to(st[j])]);
        assert forall|k: int| closed_to(s2[j]) < k < j && #[trigger] closed_look(s2[k]) implies closed_to(s2[j]) < closed_to(s2[k]) by {
            assert(s2[k] == st[k]);
        }
    }
}

/// Over nesting closed spans ([`spans_ok`]), every closed frame above
/// the innermost open non-atomic lookaround's frame (`witness::inl`)
/// closes a frame above it too (VS-napl-acc), as [`lemma_fr_top_spans`]
/// says of [`fr_top`]'s.
pub(crate) proof fn lemma_inl_spans<U>(p: &Program<U>, s: Seq<Frame>)
    requires
        spans_ok(s),
        s.len() <= usize::MAX,
    ensures
        inl(p, s) matches Some(t) ==> (t as int) < s.len() && forall|j: int|
            (t as int) < j < s.len() && #[trigger] closed_look(s[j]) ==> (t as int) < closed_to(s[j]),
    decreases s.len(),
{
    if s.len() > 0 {
        let n = s.len() - 1;
        assert(s.last() == s[n]);
        if open_look(s.last()) {
            if !(0 <= opener(s.last()).0 < p.insts@.len() && nonatomic_look(p.insts@[opener(s.last()).0])) {
                let d = s.drop_last();
                lemma_spans_prefix(s, n);
                assert(d =~= s.subrange(0, n));
                lemma_inl_spans(p, d);
                if let Some(t) = inl(p, s) {
                    assert(inl(p, s) == inl(p, d));
                    assert forall|j: int| (t as int) < j < s.len() && #[trigger] closed_look(s[j]) implies (t as int) < closed_to(s[j]) by {
                        if j < n {
                            assert(d[j] == s[j]);
                        }
                    }
                }
            }
        } else if closes(s) {
            let q = closed_to(s.last());
            let d = s.subrange(0, q);
            lemma_spans_prefix(s, q);
            lemma_inl_spans(p, d);
            assert(closed_look(s[n]));
            if let Some(t) = inl(p, s) {
                assert(inl(p, s) == inl(p, d));
                assert forall|j: int| (t as int) < j < s.len() && #[trigger] closed_look(s[j]) implies (t as int) < closed_to(s[j]) by {
                    if j < q {
                        assert(d[j] == s[j]);
                    } else if j < n {
                        assert(q < j) by {
                            assert(open_look(s[q]));
                        }
                    }
                }
            }
        } else {
            assert(!closed_look(s[n])) by {
                if closed_look(s[n]) {
                    assert(0 <= closed_to(s[n]) < n);
                }
            }
            let d = s.drop_last();
            lemma_spans_prefix(s, n);
            assert(d =~= s.subrange(0, n));
            lemma_inl_spans(p, d);
            if let Some(t) = inl(p, s) {
                assert forall|j: int| (t as int) < j < s.len() && #[trigger] closed_look(s[j]) implies (t as int) < closed_to(s[j]) by {
                    if j < n {
                        assert(d[j] == s[j]);
                    }
                }
            }
        }
    }
}

/// The closed frame a non-atomic lookaround's `LookEnd` pushes over its
/// open frame `i` (VS-napl-acc): where `witness::inl` names `i` as it
/// names it below `i + 1`, over nesting closed spans, its span nests
/// ([`spans_push`]).
pub(crate) proof fn lemma_reclose_spans<U>(p: &Program<U>, s: Seq<Frame>, i: int, f: Frame)
    requires
        spans_ok(s),
        s.len() <= usize::MAX,
        0 <= i < s.len(),
        open_look(s[i]),
        0 <= opener(s[i]).0 < p.insts@.len(),
        nonatomic_look(p.insts@[opener(s[i]).0]),
        inl(p, s) == inl(p, s.subrange(0, i + 1)),
        closed_look(f),
        closed_to(f) == i,
    ensures
        spans_push(s, f),
{
    reveal(spans_closed);
    let d = s.subrange(0, i + 1);
    assert(d.last() == s[i]);
    assert(inl(p, d) == Some(i as usize));
    lemma_inl_spans(p, s);
}

/// Over nesting closed spans ([`spans_ok`]), every closed frame above
/// the one [`fr_top`] finds closes a frame above it too (VS-napl-acc):
/// the closed spans above the topmost open lookaround's frame lie wholly
/// above it.
pub(crate) proof fn lemma_fr_top_spans(s: Seq<Frame>, look: bool)
    requires
        spans_ok(s),
    ensures
        forall|j: int| fr_top(s, look) < j < s.len() && #[trigger] closed_look(s[j]) ==> fr_top(s, look) < closed_to(s[j]),
    decreases s.len(),
{
    if s.len() > 0 {
        let n = s.len() - 1;
        assert(s.last() == s[n]);
        let t = fr_top(s, look);
        if closes(s) {
            let q = closed_to(s.last());
            let d = s.subrange(0, q);
            assert(spans_ok(d)) by {
                assert forall|j: int| 0 <= j < d.len() && #[trigger] closed_look(d[j]) implies {
                    &&& 0 <= closed_to(d[j]) < j
                    &&& open_look(d[closed_to(d[j])])
                    &&& forall|k: int| closed_to(d[j]) < k < j && #[trigger] closed_look(d[k]) ==> closed_to(d[j]) < closed_to(d[k])
                } by {
                    assert(d[j] == s[j]);
                    assert(closed_look(s[j]));
                    assert forall|k: int| closed_to(d[j]) < k < j && #[trigger] closed_look(d[k]) implies closed_to(d[j]) < closed_to(d[k]) by {
                        assert(d[k] == s[k]);
                    }
                }
            }
            lemma_fr_top_spans(d, look);
            lemma_fr_top(d, look);
            assert(t == fr_top(d, look));
            assert(closed_look(s[n]));
            assert forall|j: int| t < j < s.len() && #[trigger] closed_look(s[j]) implies t < closed_to(s[j]) by {
                if j < q {
                    assert(d[j] == s[j]);
                } else if j < n {
                    assert(q < j) by {
                        assert(open_look(s[q]));
                    }
                }
            }
        } else if frame_passed(s.last(), look) || closed_look(s.last()) {
            assert(!closed_look(s[n])) by {
                if closed_look(s[n]) {
                    assert(0 <= closed_to(s[n]) < n);
                }
            }
            let d = s.drop_last();
            assert(spans_ok(d)) by {
                assert forall|j: int| 0 <= j < d.len() && #[trigger] closed_look(d[j]) implies {
                    &&& 0 <= closed_to(d[j]) < j
                    &&& open_look(d[closed_to(d[j])])
                    &&& forall|k: int| closed_to(d[j]) < k < j && #[trigger] closed_look(d[k]) ==> closed_to(d[j]) < closed_to(d[k])
                } by {
                    assert(d[j] == s[j]);
                    assert(closed_look(s[j]));
                    assert forall|k: int| closed_to(d[j]) < k < j && #[trigger] closed_look(d[k]) implies closed_to(d[j]) < closed_to(d[k]) by {
                        assert(d[k] == s[k]);
                    }
                }
            }
            lemma_fr_top_spans(d, look);
            lemma_fr_top(d, look);
            assert(t == fr_top(d, look));
            assert forall|j: int| t < j < s.len() && #[trigger] closed_look(s[j]) implies t < closed_to(s[j]) by {
                if j < n {
                    assert(d[j] == s[j]);
                }
            }
        }
    }
}

/// Above the topmost open lookaround's frame `t` ([`fr_top`]), over
/// nesting closed spans ([`spans_ok`]), where each open look frame's
/// `LookStart` is in the body of the innermost lookaround open below it
/// (what the witness invariant's `frame_wt` gives, through
/// `witness::lemma_reach2_nested`), and `t`'s body holds no `LookStart`
/// ([`lone_body`]): no frame from `t + 1` to `m` is a look frame, open
/// or closed, so the lookarounds open below `m` are those open below
/// `t + 1` (VS-napl-acc, #2166). At an `(*ACCEPT)` of an [`acc_n`]
/// program, this is the run invariant "no closed frame above the open
/// frame", which makes `spec::top_mark` the open frame's mark.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_lone_above<U>(prog: Program<U>, s: Seq<Frame>, t: int, m: int)
    requires
        spans_ok(s),
        t == fr_top(s, true),
        0 <= t < m <= s.len(),
        open_look(s[t]),
        0 <= opener(s[t]).0 < prog.insts@.len(),
        prog.insts@[opener(s[t]).0] is LookStart,
        lone_body(prog, opener(s[t]).0),
        !(prog.insts@[prog.insts@[opener(s[t]).0]->end as int] is LookStart),
        forall|k: int|
            0 <= k < s.len() && #[trigger] open_look(s[k]) ==> 0 <= opener(s[k]).0 < prog.insts@.len()
                && prog.insts@[opener(s[k]).0] is LookStart && (alpha(s.subrange(0, k)).len() > 0
                ==> super::witness::in_body(&prog, alpha(s.subrange(0, k)).last().0, opener(s[k]).0)),
    ensures
        forall|j: int| t < j < m ==> !open_look(#[trigger] s[j]) && !closed_look(s[j]),
        alpha(s.subrange(0, m)) == alpha(s.subrange(0, t + 1)),
        alpha(s.subrange(0, t + 1)) == alpha(s.subrange(0, t)).push(opener(s[t])),
    decreases m - t,
{
    let a1 = s.subrange(0, t + 1);
    assert(a1.last() == s[t]);
    assert(a1.drop_last() =~= s.subrange(0, t));
    if m > t + 1 {
        let n = m - 1;
        lemma_lone_above(prog, s, t, n);
        let sm = s.subrange(0, m);
        assert(sm.last() == s[n]);
        assert(sm.drop_last() =~= s.subrange(0, n));
        if open_look(s[n]) {
            let x = opener(s[t]).0;
            assert(alpha(s.subrange(0, n)).last() == opener(s[t]));
            assert(super::witness::in_body(&prog, x, opener(s[n]).0));
            assert(opener(s[n]).0 != prog.insts@[x]->end as int);
            assert(!(prog.insts@[opener(s[n]).0] is LookStart));
            assert(false);
        } else if closed_look(s[n]) {
            lemma_fr_top_spans(s, true);
            let k = closed_to(s[n]);
            assert(0 <= k < n && open_look(s[k]));
            assert(t < k);
            assert(!open_look(s[k]));
            assert(false);
        } else {
            assert(!closes(sm));
            assert(alpha(sm) == alpha(sm.drop_last()));
        }
        assert forall|j: int| t < j < m implies !open_look(#[trigger] s[j]) && !closed_look(s[j]) by {
            if j < n {
            }
        }
    }
}

/// The witness invariant's justified stack (`witness::stack_wt`) of a
/// `witness::wt_prog` program nests its open frames as
/// [`lemma_lone_above`] asks (VS-napl-acc): each open look frame's
/// `LookStart` is in the body of the innermost lookaround open below it.
pub(crate) proof fn lemma_open_nested<U: CodeUnit>(p: Program<U>, s: Seq<U>, at: int, st: Seq<Frame>)
    requires
        super::witness::stack_wt(&p, s, at, st),
        wt_prog(&p),
    ensures
        forall|k: int|
            0 <= k < st.len() && #[trigger] open_look(st[k]) ==> 0 <= opener(st[k]).0 < p.insts@.len()
                && p.insts@[opener(st[k]).0] is LookStart && (alpha(st.subrange(0, k)).len() > 0
                ==> super::witness::in_body(&p, alpha(st.subrange(0, k)).last().0, opener(st[k]).0)),
{
    super::witness::lemma_wt_closed(&p);
    assert forall|k: int| 0 <= k < st.len() && #[trigger] open_look(st[k]) implies 0 <= opener(st[k]).0 < p.insts@.len()
        && p.insts@[opener(st[k]).0] is LookStart && (alpha(st.subrange(0, k)).len() > 0 ==> super::witness::in_body(
        &p,
        alpha(st.subrange(0, k)).last().0,
        opener(st[k]).0,
    )) by {
        let sg = alpha(st.subrange(0, k));
        super::witness::lemma_stack_at(&p, s, at, st, k);
        reveal(super::witness::frame_wt);
        if let Frame::Group { pc, pos, .. } = st[k] {
            assert(super::witness::reach2(&p, s, at, pc as int, pos as int, sg));
            super::witness::lemma_reach2_nested(&p, s, at, pc as int, pos as int, sg);
        }
    }
}

/// The run invariant at an `(*ACCEPT)` of a [`napl_prog`] program
/// (VS-napl-acc): reached at `(pc, pos)` with the lookarounds the
/// justified stack `st` holds open, over nesting closed spans
/// ([`spans_ok`]), the topmost open lookaround's frame `t` ([`fr_top`])
/// is a [`look_n_at`] lookaround's that encloses `pc`, and no frame
/// above it is a look frame, open or closed. The VM's invariant carries
/// `spans_ok` (`witness::stack_wt`, `witness::lemma_stack_spans`).
pub(crate) proof fn lemma_accept_above<U: CodeUnit>(p: Program<U>, s: Seq<U>, at: int, st: Seq<Frame>, pc: int, pos: int)
    requires
        super::witness::stack_wt(&p, s, at, st),
        wt_prog(&p),
        spans_ok(st),
        forall|i: int| 0 <= i < st.len() ==> #[trigger] super::spec::snap_mark(st[i]) is Some,
        napl_prog(p),
        super::spec::accept_at(p, pc),
        super::witness::reach2(&p, s, at, pc, pos, alpha(st)),
    ensures
        ({
            let t = fr_top(st, true);
            t >= 0 ==> {
                &&& open_look(st[t])
                &&& look_n_at(p, opener(st[t]).0)
                &&& super::spec::look_encl(p, opener(st[t]).0, pc)
                &&& forall|j: int| t < j < st.len() ==> !open_look(#[trigger] st[j]) && !closed_look(st[j])
            }
        }),
{
    let t = fr_top(st, true);
    lemma_fr_top(st, true);
    lemma_fr_top_alpha(st);
    if t >= 0 {
        let sg = alpha(st);
        let x = opener(st[t]).0;
        super::witness::lemma_wt_closed(&p);
        super::witness::lemma_reach2_nested(&p, s, at, pc, pos, sg);
        assert(sg.last() == opener(st[t]));
        assert(super::witness::plain_look(p.insts@[sg[sg.len() - 1].0]));
        assert(super::witness::in_body(&p, x, pc));
        assert(p.insts@[p.insts@[x]->end as int] is LookEnd);
        assert(super::spec::look_encl(p, x, pc));
        lemma_napl_prog(p);
        assert(acc_n_at(p, pc));
        assert(look_n_at(p, x) && lone_body(p, x));
        lemma_open_nested(p, s, at, st);
        lemma_lone_above(p, st, t, st.len() as int);
    }
}

/// With every frame above `i` passed over, and frame `i` a group's that
/// is not and is no closed frame, [`fr_top`] finds `i`: the frames a group's
/// end found before VS-napl.
pub(crate) proof fn lemma_fr_top_is(s: Seq<Frame>, look: bool, i: int)
    requires
        0 <= i < s.len(),
        s[i] is Group,
        !frame_passed(s[i], look),
        !closed_look(s[i]),
        forall|j: int| i < j < s.len() ==> frame_passed(#[trigger] s[j], look),
    ensures
        fr_top(s, look) == i,
    decreases s.len(),
{
    let n = s.len() - 1;
    assert(s.last() == s[n]);
    if i < n {
        assert(frame_passed(s[n], look));
        assert(!closed_look(s[n]));
        let d = s.drop_last();
        assert forall|j: int| i < j < d.len() implies frame_passed(#[trigger] d[j], look) by {
            assert(d[j] == s[j]);
        }
        assert(d[i] == s[i]);
        lemma_fr_top_is(d, look, i);
    }
}

/// A frame's snapshot is a closed marker exactly when the frame is a
/// closed frame, with the frame's `pos` as its position.
pub(crate) proof fn lemma_snap_closed(f: Frame, tr: Seq<Undo>, c: Config)
    ensures
        is_closed(snap_of(f, tr, c)) == closed_look(f),
        closed_look(f) ==> snap(snap_of(f, tr, c)).pos == closed_to(f),
{
    lemma_snap_passed(f, tr, c, true);
}

/// Over a stack's snapshots, [`top_open`] is [`fr_top`].
pub(crate) proof fn lemma_fr_top_snaps(s: Seq<Frame>, tr: Seq<Undo>, c: Config, look: bool)
    ensures
        top_open(snaps(s, tr, c), look) == fr_top(s, look),
    decreases s.len(),
{
    let sn = snaps(s, tr, c);
    if s.len() > 0 {
        let n = s.len() - 1;
        assert(s.last() == s[n]);
        assert(sn.last() == snap_of(s[n], tr, c));
        lemma_snap_closed(s[n], tr, c);
        lemma_snap_passed(s[n], tr, c, look);
        if closes(s) {
            let q = closed_to(s.last());
            assert(closes_c(sn));
            assert(snaps(s.subrange(0, q), tr, c) =~= sn.subrange(0, q));
            lemma_fr_top_snaps(s.subrange(0, q), tr, c, look);
        } else {
            assert(!closes_c(sn));
            assert(snaps(s.drop_last(), tr, c) =~= sn.drop_last());
            lemma_fr_top_snaps(s.drop_last(), tr, c, look);
        }
    }
}


/// Over frames the state model snapshots (`assert::snap_frames`: no
/// scan-substring or retry frame), [`fr_top`] with `look` set finds the
/// innermost open lookaround's frame (VS-napl): the one whose opener is
/// the last of `witness::alpha`'s, which skips a closed lookaround's frames
/// as [`fr_top`] does.
pub(crate) proof fn lemma_fr_top_alpha(s: Seq<Frame>)
    requires
        forall|i: int| 0 <= i < s.len() ==> #[trigger] super::spec::snap_mark(s[i]) is Some,
    ensures
        fr_top(s, true) >= 0 ==> open_look(s[fr_top(s, true)]) && alpha(s) == alpha(s.subrange(0, fr_top(s, true))).push(
            opener(s[fr_top(s, true)]),
        ),
        fr_top(s, true) < 0 ==> alpha(s).len() == 0,
    decreases s.len(),
{
    lemma_fr_top(s, true);
    if s.len() > 0 {
        let n = s.len() - 1;
        assert(s.last() == s[n]);
        assert(super::spec::snap_mark(s[n]) is Some);
        let t = fr_top(s, true);
        if closes(s) {
            let q = closed_to(s.last());
            let d = s.subrange(0, q);
            assert forall|i: int| 0 <= i < d.len() implies #[trigger] super::spec::snap_mark(d[i]) is Some by {
                assert(d[i] == s[i]);
            }
            lemma_fr_top_alpha(d);
            lemma_fr_top(d, true);
            if t >= 0 {
                assert(d[t] == s[t]);
                assert(d.subrange(0, t) =~= s.subrange(0, t));
            }
        } else if frame_passed(s.last(), true) || closed_look(s.last()) {
            let d = s.drop_last();
            assert forall|i: int| 0 <= i < d.len() implies #[trigger] super::spec::snap_mark(d[i]) is Some by {
                assert(d[i] == s[i]);
            }
            lemma_fr_top_alpha(d);
            lemma_fr_top(d, true);
            assert(!open_look(s.last()));
            if t >= 0 {
                assert(d[t] == s[t]);
                assert(d.subrange(0, t) =~= s.subrange(0, t));
            }
        } else {
            assert(open_look(s.last()));
            assert(s.drop_last() =~= s.subrange(0, n));
        }
    }
}

/// Over frames the state model snapshots, the innermost open lookaround's
/// frame ([`fr_top`] with `look` set), when it is a non-atomic
/// lookaround's, is the one `witness::inl` names (VS-napl): the frame
/// `MatchState::open_look` holds when the machine is settled.
pub(crate) proof fn lemma_fr_top_inl<U>(p: &Program<U>, s: Seq<Frame>)
    requires
        forall|i: int| 0 <= i < s.len() ==> #[trigger] super::spec::snap_mark(s[i]) is Some,
        fr_top(s, true) >= 0,
        0 <= opener(s[fr_top(s, true)]).0 < p.insts@.len(),
        nonatomic_look(p.insts@[opener(s[fr_top(s, true)]).0]),
    ensures
        inl(p, s) == Some(fr_top(s, true) as usize),
    decreases s.len(),
{
    lemma_fr_top(s, true);
    let n = s.len() - 1;
    assert(s.last() == s[n]);
    assert(super::spec::snap_mark(s[n]) is Some);
    let t = fr_top(s, true);
    if closes(s) {
        let q = closed_to(s.last());
        let d = s.subrange(0, q);
        assert forall|i: int| 0 <= i < d.len() implies #[trigger] super::spec::snap_mark(d[i]) is Some by {
            assert(d[i] == s[i]);
        }
        lemma_fr_top(d, true);
        assert(d[t] == s[t]);
        lemma_fr_top_inl(p, d);
        assert(!open_look(s.last()));
    } else if frame_passed(s.last(), true) || closed_look(s.last()) {
        let d = s.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies #[trigger] super::spec::snap_mark(d[i]) is Some by {
            assert(d[i] == s[i]);
        }
        lemma_fr_top(d, true);
        assert(d[t] == s[t]);
        lemma_fr_top_inl(p, d);
        assert(!open_look(s.last()));
    } else {
        assert(open_look(s.last()));
    }
}


// ---- The verbs' contexts ----

/// A lookaround's mark `ch` is a `spec::look_gc_at` one's (VS-napl): no
/// [`look_n_at`] lookaround's mark and no closed marker, which
/// `spec::mark_ok` allows besides, and which the verbs' contexts
/// (`spec::stack_ctx`, over the runs native code takes) never hold.
pub(crate) open spec fn mark_gc<U>(prog: Program<U>, ch: ChoiceC) -> bool {
    match ch {
        ChoiceC::Mark(x, k) => k is Look ==> super::spec::look_gc_at(prog, x.pc),
        _ => true,
    }
}

/// Every mark of `stack` is [`mark_gc`].
pub(crate) open spec fn marks_gc<U>(prog: Program<U>, stack: Seq<ChoiceC>) -> bool {
    forall|i: int| 0 <= i < stack.len() ==> mark_gc(prog, #[trigger] stack[i])
}

/// [`marks_gc`] is kept by a prefix and by a push of a [`mark_gc`]
/// choice point.
pub(crate) proof fn lemma_marks_gc<U>(prog: Program<U>, stack: Seq<ChoiceC>)
    ensures
        forall|i: int| 0 <= i <= stack.len() && #[trigger] marks_gc(prog, stack) ==> marks_gc(prog, stack.subrange(0, i)),
        forall|ch: ChoiceC| marks_gc(prog, stack) && mark_gc(prog, ch) ==> #[trigger] marks_gc(prog, stack.push(ch)),
{
    assert forall|i: int| 0 <= i <= stack.len() && #[trigger] marks_gc(prog, stack) implies marks_gc(prog, stack.subrange(0, i)) by {
        assert forall|k: int| 0 <= k < stack.subrange(0, i).len() implies mark_gc(prog, #[trigger] stack.subrange(0, i)[k]) by {
            assert(stack.subrange(0, i)[k] == stack[k]);
        }
    }
    assert forall|ch: ChoiceC| marks_gc(prog, stack) && mark_gc(prog, ch) implies #[trigger] marks_gc(prog, stack.push(ch)) by {
        assert forall|k: int| 0 <= k < stack.push(ch).len() implies mark_gc(prog, #[trigger] stack.push(ch)[k]) by {
            if k < stack.len() {
                assert(stack.push(ch)[k] == stack[k]);
            }
        }
    }
}


// ---- The run's steps ----

/// `vm_run_cv` at a group's start or end that neither `spec::group_step`
/// nor `spec::cond_step` takes (VS-napl): [`napl_step`]'s, for its cost
/// in fuel ([`napl_cost`]).
pub(crate) proof fn lemma_run_cv_napl<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, k: nat)
    requires
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] is LookStart || prog.insts@[c.pc] is LookEnd || prog.insts@[c.pc] is AtomicEnd,
        !look1_at(prog, c.pc),
        super::spec::group_step(prog, v, c, stack) is Stuck,
        super::spec::cond_step(prog, v, c, stack) is Stuck,
    ensures
        super::spec::vm_run_cv(prog, v, c, stack, k + napl_cost(prog, c)) == match napl_step(prog, v, c, stack) {
            GroupNext::Go(n, st) => super::spec::vm_run_cv(prog, v, n, st, k),
            GroupNext::Back(st) => super::spec::vm_back_cv(prog, v, st, k),
            // VS-vlb: a variable-length lookbehind's step, for its cost.
            GroupNext::Stuck => if super::spec_vlb::vlb_step(prog, v, c, stack) is Stuck {
                super::spec_scs::scs_run_cv(prog, v, c, stack, k + napl_cost(prog, c))
            } else if k + napl_cost(prog, c) >= super::spec_vlb::vlb_cost(prog, c, stack) {
                match super::spec_vlb::vlb_step(prog, v, c, stack) {
                    GroupNext::Go(n, st) => super::spec::vm_run_cv(prog, v, n, st, (k + napl_cost(prog, c) - super::spec_vlb::vlb_cost(prog, c, stack)) as nat),
                    GroupNext::Back(st) => super::spec::vm_back_cv(prog, v, st, (k + napl_cost(prog, c) - super::spec_vlb::vlb_cost(prog, c, stack)) as nat),
                    GroupNext::Stuck => None,
                }
            } else {
                None
            },
        },
{
    reveal_with_fuel(super::spec::vm_run_cv, 1);
    assert(super::spec::verb_kind(prog, c.pc) is None);
    assert(!super::spec::accept_at(prog, c.pc));
    assert(!super::spec::local_item(prog.insts@[c.pc]));
    assert(!super::spec::state_inst(prog.insts@[c.pc]));
}

/// Where `spec::top_mark` meets a closed marker first, `spec::group_step`
/// and `spec::cond_step` take no group's end (VS-napl), and neither takes
/// a [`look_n_at`] lookaround's start, nor its end where `spec::top_mark`
/// finds its mark.
pub(crate) proof fn lemma_napl_not_g<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>)
    requires
        0 <= c.pc < prog.insts@.len(),
        ({
            ||| prog.insts@[c.pc] is LookStart && look_n_at(prog, c.pc)
            ||| prog.insts@[c.pc] is AtomicEnd && 0 <= top_mark(stack, false) && is_closed(stack[top_mark(stack, false)])
            ||| prog.insts@[c.pc] is LookEnd && 0 <= top_mark(stack, true) && (is_closed(stack[top_mark(stack, true)])
                || look_n_at(prog, snap(stack[top_mark(stack, true)]).pc))
        }),
    ensures
        super::spec::group_step(prog, v, c, stack) is Stuck,
        super::spec::cond_step(prog, v, c, stack) is Stuck,
{
    super::spec::lemma_top_mark(stack, false);
    super::spec::lemma_top_mark(stack, true);
    if prog.insts@[c.pc] is LookStart && look_n_at(prog, c.pc) {
        lemma_look_n_apart(prog, c.pc);
    }
    if prog.insts@[c.pc] is LookEnd {
        let i = top_mark(stack, true);
        let m = snap(stack[i]);
        if look_n_at(prog, m.pc) {
            lemma_look_n_apart(prog, m.pc);
        }
    }
}

/// [`napl_step`] at an `AtomicEnd` whose [`top_open`] mark at `t` is an
/// atomic group's: the stack cut to below it, on past the `AtomicEnd`.
pub(crate) proof fn lemma_napl_atomic_end<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, t: int)
    requires
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] is AtomicEnd,
        top_open(stack, false) == t,
        0 <= t < stack.len(),
        stack[t] matches ChoiceC::Mark(_, k) && k is Atomic,
    ensures
        napl_step(prog, v, c, stack) == GroupNext::Go(moved(c, c.pc + 1, c.pos), stack.subrange(0, t)),
        napl_cost(prog, c) == 1,
{
    reveal(napl_step);
}

/// [`napl_step`] at a `LookEnd` whose [`top_open`] mark at `t` is that of a
/// lookaround it ends: a [`look_n_at`] one's keeps the stack with a closed
/// marker over it, on past the `LookEnd` at the mark's position; a
/// `spec::look_g_at` one's ends it as `spec::group_step` would.
pub(crate) proof fn lemma_napl_look_end<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, t: int)
    requires
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] is LookEnd,
        top_open(stack, true) == t,
        0 <= t < stack.len(),
        stack[t] matches ChoiceC::Mark(m, _) && (look_n_at(prog, m.pc) || look_g_at(prog, m.pc)) && prog.insts@[m.pc]->end
            as int == c.pc,
    ensures
        napl_cost(prog, c) == 1,
        ({
            let m = snap(stack[t]);
            napl_step(prog, v, c, stack) == if look_n_at(prog, m.pc) {
                GroupNext::Go(moved(c, c.pc + 1, m.pos), stack.push(closed_mark(c, t)))
            } else if mark_neg(prog, m, MarkKind::Look) {
                GroupNext::Back(stack.subrange(0, t))
            } else {
                GroupNext::Go(moved(c, c.pc + 1, m.pos), stack.subrange(0, t))
            }
        }),
{
    reveal(napl_step);
    let m = snap(stack[t]);
    if look_n_at(prog, m.pc) {
        lemma_look_n_apart(prog, m.pc);
    }
}

/// [`napl_step`] at the `LookStart` of a [`look_n_at`] lookaround: its
/// mark pushed and on into its body, a lookbehind's moved back by its
/// length, or with fewer units than that above the floor, backtracking.
pub(crate) proof fn lemma_napl_look_start<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>)
    requires
        look_n_at(prog, c.pc),
    ensures
        napl_cost(prog, c) == 2,
        napl_step(prog, v, c, stack) == match prog.insts@[c.pc]->look.kind {
            LookKind::Behind { max, .. } => if prog.utf && max > 0 {
                super::spec_lbu::behind_u(prog, v, c, stack, max, false, prog.insts@[c.pc]->end as int)
            } else if c.pos - v.floor >= max as int {
                GroupNext::Go(moved(c, c.pc + 1, c.pos - max as int), stack.push(ChoiceC::Mark(c, MarkKind::Look)))
            } else {
                GroupNext::Back(stack)
            },
            _ => GroupNext::Go(moved(c, c.pc + 1, c.pos), stack.push(ChoiceC::Mark(c, MarkKind::Look))),
        },
{
    reveal(napl_step);
}

/// Where [`napl_step`] takes the `LookStart` of a [`look_n_at`]
/// lookbehind, in either mode (N-lb-w, #2402): on into its body at or
/// before the position and, from at or past the floor, at or past the
/// floor, with its mark pushed; or back with the stack as it was. Never
/// stuck. In UTF mode the walk back is by characters
/// (`spec_lbu::behind_u`), so this is all a caller learns of the place.
pub(crate) proof fn lemma_napl_behind_u<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    max: u32,
)
    requires
        look_n_at(prog, c.pc),
        prog.insts@[c.pc] matches Inst::LookStart { look, .. } && (look.kind matches LookKind::Behind { max: x, .. }
            && x == max),
    ensures
        napl_step(prog, v, c, stack) matches GroupNext::Go(n, st) ==> n == moved(c, c.pc + 1, n.pos) && st
            == stack.push(ChoiceC::Mark(c, MarkKind::Look)) && n.pos <= c.pos && (v.floor <= c.pos ==> v.floor
            <= n.pos),
        napl_step(prog, v, c, stack) matches GroupNext::Back(st) ==> st == stack,
        !(napl_step(prog, v, c, stack) is Stuck),
        // With `max` ASCII units above the floor before the position, it
        // moves back `max` units, as outside UTF mode.
        0 <= v.floor && v.floor + max as int <= c.pos <= v.s.len() && (forall|j: int|
            c.pos - max as int <= j < c.pos ==> (#[trigger] v.s[j]).spec_value() < 0x80) ==> napl_step(prog, v, c, stack)
            == GroupNext::Go(moved(c, c.pc + 1, c.pos - max as int), stack.push(ChoiceC::Mark(c, MarkKind::Look))),
        // With fewer than `max` units above the floor, it backtracks.
        0 <= v.floor <= c.pos && c.pos - v.floor < max as int ==> napl_step(prog, v, c, stack) == GroupNext::Back(stack),
{
    lemma_napl_look_start(prog, v, c, stack);
    let end = prog.insts@[c.pc]->end as int;
    if prog.utf && max > 0 {
        super::spec_lbu::lemma_behind_u_places(prog, v, c, stack, max, false, end);
        if 0 <= v.floor && v.floor + max as int <= c.pos <= v.s.len() && (forall|j: int|
            c.pos - max as int <= j < c.pos ==> (#[trigger] v.s[j]).spec_value() < 0x80) {
            super::spec_lbu::lemma_behind_u_ascii(prog, v, c, stack, max, false, end);
        }
        if 0 <= v.floor <= c.pos && c.pos - v.floor < max as int {
            super::spec_lbu::lemma_behind_u_short(prog, v, c, stack, max, false, end);
        }
    }
}

/// A group's end over the frames `s` whose [`fr_top`] frame is `i` reads,
/// over their snapshots, as [`top_open`]'s mark at `i`; `spec::top_mark`
/// finds it too, or a closed marker first, and with no closed frame it
/// finds it (VS-napl).
pub(crate) proof fn lemma_top_group_c(s: Seq<Frame>, tr: Seq<Undo>, c: Config, look: bool, i: int)
    requires
        0 <= i < s.len(),
        fr_top(s, look) == i,
    ensures
        top_open(snaps(s, tr, c), look) == i,
        0 <= top_mark(snaps(s, tr, c), look) < s.len(),
        top_mark(snaps(s, tr, c), look) == i || is_closed(snaps(s, tr, c)[top_mark(snaps(s, tr, c), look)]),
        no_closed_frames(s) ==> top_mark(snaps(s, tr, c), look) == i,
{
    let sn = snaps(s, tr, c);
    lemma_fr_top_snaps(s, tr, c, look);
    lemma_top_open_or(sn, look);
    super::spec::lemma_top_mark(sn, look);
    if no_closed_frames(s) {
        reveal(no_closed_frames);
        assert forall|j: int| 0 <= j < sn.len() implies !#[trigger] is_closed(sn[j]) by {
            lemma_snap_closed(s[j], tr, c);
        }
        lemma_top_open_none(sn, look);
    }
}


/// No frame of `s` is a closed frame (`witness::closed_look`): the
/// stacks of a program with no non-atomic lookaround (VS-napl).
#[verifier::opaque]
pub(crate) open spec fn no_closed_frames(s: Seq<Frame>) -> bool {
    forall|j: int| 0 <= j < s.len() ==> !closed_look(#[trigger] s[j])
}

/// The frames whose snapshots are marks of a program that is no
/// [`napl_prog`] one hold no closed frame: a closed frame's snapshot is a
/// closed marker, which `spec::mark_ok` admits only in such a program.
pub(crate) proof fn lemma_no_closed_frames<U>(prog: Program<U>, s: Seq<Frame>, tr: Seq<Undo>, c: Config)
    requires
        super::spec::marks_ok(prog, snaps(s, tr, c)),
        !napl_prog(prog),
        !super::spec_scs::scs_prog(prog),
    ensures
        no_closed_frames(s),
{
    reveal(no_closed_frames);
    assert forall|j: int| 0 <= j < s.len() implies !closed_look(#[trigger] s[j]) by {
        lemma_snap_closed(s[j], tr, c);
        assert(super::spec::mark_ok(prog, snaps(s, tr, c)[j]));
    }
}

/// An example (VS-napl): `(?*)` with a body of two jumps, as
/// `LookStart; Jump; Jump; LookEnd; Match`. The `LookStart` pushes its mark
/// and goes into the body; the `LookEnd` keeps that mark, pushes a closed
/// marker over it and goes on at the position the lookaround started; and
/// over the two, a later `LookEnd` finds no open lookaround, the closed
/// marker skipping its own. A step that cut the stack, as an atomic
/// lookaround's end does, would leave no mark to backtrack into.
pub(crate) proof fn lemma_napl_example<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config)
    requires
        prog.insts@ == seq![
            Inst::LookStart {
                look: super::prog::Look { kind: LookKind::Ahead, negated: false, atomic: false },
                end: 3,
                cond_no: None,
            },
            Inst::Jump(2),
            Inst::Jump(3),
            Inst::LookEnd,
            Inst::Match,
        ],
        c.pc == 0,
    ensures
        look_n_at(prog, 0),
        napl_step(prog, v, c, Seq::<ChoiceC>::empty()) == GroupNext::Go(
            moved(c, 1, c.pos),
            seq![ChoiceC::Mark(c, MarkKind::Look)],
        ),
        ({
            let e = moved(c, 3, c.pos + 1);
            let st = seq![ChoiceC::Mark(c, MarkKind::Look)];
            &&& napl_step(prog, v, e, st) == GroupNext::Go(moved(e, 4, c.pos), st.push(closed_mark(e, 0)))
            &&& top_open(st.push(closed_mark(e, 0)), true) == -1
        }),
{
    reveal(napl_step);
    assert(!look1_at(prog, 0));
    assert(look_n_at(prog, 0));
    let e = moved(c, 3, c.pos + 1);
    let st = seq![ChoiceC::Mark(c, MarkKind::Look)];
    assert(Seq::<ChoiceC>::empty().push(ChoiceC::Mark(c, MarkKind::Look)) =~= st);
    reveal_with_fuel(top_open, 3);
    assert(top_open(st, true) == 0) by {
        assert(!closes_c(st));
        assert(!passed(st.last(), true) && !is_closed(st.last()));
    }
    let s2 = st.push(closed_mark(e, 0));
    assert(closes_c(s2));
    assert(s2.subrange(0, 0) =~= Seq::<ChoiceC>::empty());
}

// ---- `(*ACCEPT)` in a non-atomic body (VS-napl-acc, #2166) ----

/// How `(*ACCEPT)` ends the [`look_n_at`] lookaround whose mark `m` is at
/// `t` of `stack` (VS-napl-acc, #2166): `spec::accept_look`'s arm for
/// one. The VM's `verbs::accept_to` finds its open frame and
/// `assert::look_end(m, true)` takes the atomic exit (`a.atomic() ||
/// accept`), as it does for a positive `spec::look_g_at` lookaround: the
/// stack cut to below the mark (`open_look` restored from the trail),
/// and on past the `LookEnd` at the mark's position with the match start
/// put back. No closed marker is pushed: nothing that follows can
/// backtrack into the body.
pub(crate) open spec fn accept_n<U>(prog: Program<U>, c: Config, m: Config, stack: Seq<ChoiceC>, t: int) -> GroupNext {
    GroupNext::Go(Config { pc: prog.insts@[m.pc]->end as int + 1, pos: m.pos, start: m.start, ..c }, stack.subrange(0, t))
}

/// The body of the lookaround at `s` holds no other `LookStart`
/// (VS-napl-acc): no lookaround runs inside it, so no closed marker is
/// ever above its mark, and `spec::top_mark` and [`top_open`] find the
/// same mark from inside it.
pub(crate) open spec fn lone_body<U>(prog: Program<U>, s: int) -> bool {
    forall|j: int| s < j < prog.insts@[s]->end as int ==> !(#[trigger] prog.insts@[j] is LookStart)
}

/// The `(*ACCEPT)` at `k` is one a non-atomic body ends (VS-napl-acc):
/// a lookaround encloses it (`spec::look_encl`), and every one that does
/// is a [`look_n_at`] lookaround whose body is a [`lone_body`]. So no
/// `spec::look_gc_at` lookaround encloses it, and no other lookaround is
/// inside the one that does (two that enclose it would nest, the inner
/// one's `LookStart` in the outer one's body).
pub(crate) open spec fn acc_n_at<U>(prog: Program<U>, k: int) -> bool {
    &&& exists|s: int| #[trigger] super::spec::look_encl(prog, s, k)
    &&& forall|s: int| #[trigger] super::spec::look_encl(prog, s, k) ==> look_n_at(prog, s) && lone_body(prog, s)
}

/// Every `(*ACCEPT)` of `prog` is an [`acc_n_at`] one (VS-napl-acc): the
/// admission [`napl_prog`] asks in place of `spec::no_accept`, under
/// which the VM's `(*ACCEPT)` proofs cover a non-atomic body.
pub(crate) open spec fn acc_n<U>(prog: Program<U>) -> bool {
    forall|k: int| #[trigger] super::spec::accept_at(prog, k) ==> acc_n_at(prog, k)
}

/// `spec::no_accept` is [`acc_n`]: a program with no `(*ACCEPT)` meets
/// it, so [`napl_prog`] with [`acc_n`] in place of `spec::no_accept`
/// admits every program it admitted with `spec::no_accept`.
pub(crate) proof fn lemma_no_accept_acc_n<U>(prog: Program<U>)
    requires
        super::spec::no_accept(prog),
    ensures
        acc_n(prog),
{
}

/// What [`acc_n`] says of an `(*ACCEPT)` at `k`: some lookaround encloses
/// it, and none that does is a `spec::look_gc_at` one, a one-step one or
/// a condition's. The facts `linear::native::btaccept::lemma_accept_step`
/// reads through [`lemma_napl_not_at`]: its
/// `btsim::accept_ok` asks either that no lookaround encloses `k`
/// (`btsim::no_encl`) or that a `look_gc_at` one does, so neither holds
/// in an [`acc_n`] program with BT-napl's flag.
pub(crate) proof fn lemma_acc_n_encl<U>(prog: Program<U>, k: int)
    requires
        acc_n(prog),
        super::spec::accept_at(prog, k),
    ensures
        exists|s: int| #[trigger] super::spec::look_encl(prog, s, k),
        forall|s: int|
            #[trigger] super::spec::look_encl(prog, s, k) ==> look_n_at(prog, s) && !super::spec::look_gc_at(prog, s)
                && !look1_at(prog, s),
{
    assert(acc_n_at(prog, k));
    assert forall|s: int| #[trigger] super::spec::look_encl(prog, s, k) implies look_n_at(prog, s) && !super::spec::look_gc_at(
        prog,
        s,
    ) && !look1_at(prog, s) by {
        lemma_look_n_apart(prog, s);
    }
}

/// `(*ACCEPT)` from `c` in a non-atomic body (VS-napl-acc): where the
/// topmost lookaround's mark (`spec::top_mark`) is a [`look_n_at`] one's
/// that encloses `c.pc`, over a stack with no recursion's mark, the
/// state model's step (`spec::accept_step`) is [`accept_n`]'s: the stack
/// cut to below the mark and on past its `LookEnd` at the mark's
/// position with the match start put back. That mark is the one
/// [`top_open`] finds, which the VM's `assert::find_open` finds through
/// its frames ([`lemma_fr_top_snaps`]), and the one `spec::accept_to`
/// finds, as `verbs::accept_to` does.
pub(crate) proof fn lemma_accept_n_step<U>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>)
    requires
        super::spec::accept_at(prog, c.pc),
        super::spec::no_rec_stack(stack),
        0 <= top_mark(stack, true),
        stack[top_mark(stack, true)] matches ChoiceC::Mark(m, _) && look_n_at(prog, m.pc) && super::spec::look_encl(
            prog,
            m.pc,
            c.pc,
        ),
    ensures
        ({
            let t = top_mark(stack, true);
            let m = snap(stack[t]);
            &&& top_open(stack, true) == t
            &&& super::spec::accept_to(prog, stack, c.pc, 0) == t
            &&& super::spec::accept_step(prog, v, c, stack) == GroupNext::Go(
                Config { pc: prog.insts@[m.pc]->end as int + 1, pos: m.pos, start: m.start, ..c },
                stack.subrange(0, t),
            )
        }),
{
    let t = top_mark(stack, true);
    super::spec::lemma_top_mark(stack, true);
    super::spec::lemma_accept_to_top(prog, stack, c.pc);
    let m = snap(stack[t]);
    assert(!is_closed(stack[t]));
    lemma_top_open_mark(stack, true);
    lemma_look_n_apart(prog, m.pc);
}

/// Every look frame of `s` is open or closed (VS-napl-acc): the frames
/// `assert::frames_g` names in a program with an `(*ACCEPT)`, which has
/// no scan_substring's or variable-length lookbehind's frame. It widens
/// `verbs::looks_open` by the closed frames of a [`napl_prog`] program.
pub(crate) open spec fn looks_oc(s: Seq<Frame>) -> bool {
    forall|i: int|
        0 <= i < s.len() ==> (#[trigger] s[i] matches Frame::Group { kind, aux, .. } ==> (kind == super::stack::GroupKind::Look
            ==> aux == super::verbs::LOOK_OPEN || aux == 1))
}

/// The frames `assert::frames_g` names, in a program with neither a
/// scan_substring nor a variable-length lookbehind, are [`looks_oc`]'s.
pub(crate) proof fn lemma_frames_g_oc<U>(prog: Program<U>, s: Seq<Frame>)
    requires
        super::assert::frames_g(prog, s),
        !super::spec_scs::scs_prog(prog),
        !super::spec_vlb::vlb_prog(prog),
    ensures
        looks_oc(s),
{
    reveal(super::assert::frames_g);
    assert forall|i: int| 0 <= i < s.len() implies (#[trigger] s[i] matches Frame::Group { kind, aux, .. } ==> (kind
        == super::stack::GroupKind::Look ==> aux == super::verbs::LOOK_OPEN || aux == 1)) by {
        assert(super::spec::snap_mark(s[i]) is Some);
    }
}

/// `verbs::frames_accept_to` is the state model's `spec::accept_to` over
/// the frames' snapshots (VS-napl-acc), as `verbs::lemma_frames_accept_to`
/// says, over [`looks_oc`]'s frames too: a closed frame's snapshot is a
/// closed marker ([`is_closed`]), at instruction -1, which encloses
/// nothing, as the scan passes over a closed frame.
pub(crate) proof fn lemma_frames_accept_to_oc<U>(prog: Program<U>, s: Seq<Frame>, tr: Seq<Undo>, c: Config, pc: int, rets: nat)
    requires
        looks_oc(s),
    ensures
        super::verbs::frames_accept_to(prog, s, pc, rets) == super::spec::accept_to(prog, snaps(s, tr, c), pc, rets),
    decreases s.len(),
{
    let sn = snaps(s, tr, c);
    if s.len() > 0 {
        let d = s.drop_last();
        assert(snaps(d, tr, c) =~= sn.drop_last());
        assert(looks_oc(d)) by {
            assert forall|i: int| 0 <= i < d.len() implies (#[trigger] d[i] matches Frame::Group { kind, aux, .. } ==> (kind
                == super::stack::GroupKind::Look ==> aux == super::verbs::LOOK_OPEN || aux == 1)) by {
                assert(d[i] == s[i]);
            }
        }
        assert(s.last() == s[s.len() - 1]);
        assert(sn.last() == sn[sn.len() - 1]);
        lemma_snap_closed(s.last(), tr, c);
        lemma_frames_accept_to_oc(prog, d, tr, c, pc, rets);
        lemma_frames_accept_to_oc(prog, d, tr, c, pc, rets + 1);
        if rets > 0 {
            lemma_frames_accept_to_oc(prog, d, tr, c, pc, (rets - 1) as nat);
        }
    }
}

/// What `(*ACCEPT)` at `at` reads of the open frame `i` of the [`look_n_at`]
/// lookaround at `pc` that it ends (VS-napl-acc): the lookaround encloses
/// it, and no closed frame is above the open frame, so that
/// `spec::top_mark` over the snapshots finds the open frame's mark.
pub(crate) open spec fn accept_above<U>(prog: Program<U>, st: Seq<Frame>, i: int, pc: int, at: int) -> bool {
    &&& super::spec::look_encl(prog, pc, at)
    &&& forall|j: int| i < j < st.len() ==> !closed_look(#[trigger] st[j])
}

/// With no closed frame above [`fr_top`]'s frame `i`, `spec::top_mark`
/// over the snapshots finds `i` too (VS-napl-acc): every frame above it
/// is passed over, as [`lemma_top_group_c`] says of a stack with no closed
/// frame at all.
pub(crate) proof fn lemma_top_mark_above(s: Seq<Frame>, tr: Seq<Undo>, c: Config, i: int)
    requires
        0 <= i < s.len(),
        fr_top(s, true) == i,
        forall|j: int| i < j < s.len() ==> !closed_look(#[trigger] s[j]),
    ensures
        top_mark(snaps(s, tr, c), true) == i,
    decreases s.len(),
{
    let sn = snaps(s, tr, c);
    let n = s.len() - 1;
    assert(s.last() == s[n]);
    assert(sn.last() == snap_of(s[n], tr, c));
    lemma_snap_passed(s[n], tr, c, true);
    lemma_fr_top(s, true);
    if i < n {
        assert(!closed_look(s[n]));
        assert(frame_passed(s.last(), true));
        let d = s.drop_last();
        assert(snaps(d, tr, c) =~= sn.drop_last());
        assert forall|j: int| i < j < d.len() implies !closed_look(#[trigger] d[j]) by {
            assert(d[j] == s[j]);
        }
        lemma_top_mark_above(d, tr, c, i);
    }
}

/// The run invariant at an `(*ACCEPT)` of a [`napl_prog`] program, from
/// the machine `a` (VS-napl-acc): the topmost lookaround's frame `i`
/// ([`super::assert::top_group`]) is a [`look_n_at`] lookaround's, and
/// [`accept_above`] holds, from the witness invariant
/// ([`lemma_accept_above`]).
pub(crate) proof fn lemma_accept_n_above<'a, 's, U: CodeUnit>(a: &super::exec::Machine<'a, 's, U>, i: int)
    requires
        a.window(),
        a.cur_wt(),
        a.covered(),
        super::assert::frames_g(*a.prog, a.state.stack@),
        napl_prog(*a.prog),
        super::spec::accept_at(*a.prog, a.pc as int),
        super::assert::top_group(a.state.stack@, i, true),
    ensures
        a.stack_seq()[i] is Group,
        look_n_at(*a.prog, a.stack_seq()[i]->Group_pc as int),
        accept_above(*a.prog, a.stack_seq(), i, a.stack_seq()[i]->Group_pc as int, a.pc as int),
{
    let st = a.state.stack@;
    super::assert::lemma_top_group(st, i, true);
    super::assert::lemma_frames_g_snap(*a.prog, st);
    lemma_napl_prog(*a.prog);
    super::witness::lemma_stack_spans(a.prog, a.whole@, a.input.at as int, st);
    lemma_accept_above(*a.prog, a.whole@, a.input.at as int, st, a.pc as int, a.pos as int);
    assert forall|j: int| i < j < st.len() implies !closed_look(#[trigger] st[j]) by {
        assert(!open_look(st[j]) && !closed_look(st[j]));
    }
}

/// The innermost of a stack's open lookarounds (`witness::opens`) is a
/// lookaround's mark on it (VS-napl-acc), at the index returned.
pub(crate) proof fn lemma_opens_last(st: Seq<ChoiceC>) -> (k: int)
    requires
        super::witness::opens(st).len() > 0,
    ensures
        0 <= k < st.len(),
        st[k] matches ChoiceC::Mark(m, kk) && kk is Look && (m.pc, m.pos) == super::witness::opens(st).last(),
    decreases st.len(),
{
    let n = st.len() - 1;
    assert(st.last() == st[n]);
    if closes_c(st) {
        let d = st.subrange(0, snap(st.last()).pos);
        let k = lemma_opens_last(d);
        assert(d[k] == st[k]);
        k
    } else {
        let d = st.drop_last();
        if let ChoiceC::Mark(m, kk) = st.last() {
            if kk is Look && !is_closed(st.last()) && !super::spec_scs::restore_pc(m.pc) {
                n
            } else {
                let k = lemma_opens_last(d);
                assert(d[k] == st[k]);
                k
            }
        } else {
            let k = lemma_opens_last(d);
            assert(d[k] == st[k]);
            k
        }
    }
}

/// Where `spec::accept_to` finds nothing over a stack with no
/// recursion's mark, no lookaround's mark on it encloses `pc`
/// (VS-napl-acc).
pub(crate) proof fn lemma_accept_to_none<U>(prog: Program<U>, st: Seq<ChoiceC>, pc: int, k: int)
    requires
        super::spec::no_rec_stack(st),
        super::spec::accept_to(prog, st, pc, 0) < 0,
        0 <= k < st.len(),
        st[k] matches ChoiceC::Mark(_, kk) && kk is Look,
    ensures
        !super::spec::look_encl(prog, st[k]->Mark_0.pc, pc),
    decreases st.len(),
{
    let n = st.len() - 1;
    let d = st.drop_last();
    assert(st.last() == st[n]);
    assert(!(st[n] is Rec));
    if k < n {
        assert(super::spec::accept_to(prog, d, pc, 0) < 0);
        assert(d[k] == st[k]);
        assert(super::spec::no_rec_stack(d)) by {
            assert forall|i: int| 0 <= i < d.len() implies !(#[trigger] d[i] is Rec) by {
                assert(d[i] == st[i]);
            }
        }
        lemma_accept_to_none(prog, d, pc, k);
    }
}

/// At an `(*ACCEPT)` that `spec::accept_to` finds no lookaround's mark
/// for, over a stack with no recursion's mark, no lookaround is open
/// (VS-napl-acc): the innermost open one's body would hold the verb
/// (`witness::nested`), and its mark is on the stack
/// ([`lemma_opens_last`]), closed markers or not.
pub(crate) proof fn lemma_accept_top_v<U: CodeUnit>(p: &Program<U>, s: Seq<U>, at: int, n: int, c: Config, st: Seq<ChoiceC>)
    requires
        super::witness::cfg_reach_g(p, s, at, n, c, super::witness::opens(st)),
        super::witness::bodies_closed(p),
        super::spec::accept_at(*p, c.pc),
        super::spec::no_rec_stack(st),
        super::spec::accept_to(*p, st, c.pc, 0) < 0,
    ensures
        super::witness::opens(st).len() == 0,
{
    let sg = super::witness::opens(st);
    if sg.len() > 0 {
        let k = lemma_opens_last(st);
        let m = st[k]->Mark_0;
        super::witness::lemma_reach2_nested(p, s, at, c.pc, c.pos, sg);
        assert(sg.last() == sg[sg.len() - 1]);
        assert(super::witness::in_body(p, m.pc, c.pc));
        assert(super::witness::plain_look(p.insts@[m.pc]));
        assert(p.insts@[super::witness::body_end(p.insts@[m.pc])] is LookEnd);
        assert(super::spec::look_encl(*p, m.pc, c.pc));
        lemma_accept_to_none(*p, st, c.pc, k);
    }
}

/// What `assert::close` keeps from `a` (the machine before the cut) when
/// it puts back an outer lookaround (VS-napl-acc): what the state model
/// reads, a trail entry more memory at most, and the snapshots of the
/// frames it keeps, read over `a`'s trail and state.
pub(crate) open spec fn closed_n<'a, 's, U: CodeUnit>(
    a: &super::exec::Machine<'a, 's, U>,
    b: &super::exec::Machine<'a, 's, U>,
) -> bool {
    &&& b.state.mark == a.state.mark
    &&& b.state.regs@ == a.state.regs@
    &&& b.state.slots@ == a.state.slots@
    &&& b.state.start == a.state.start
    &&& b.in_scs == a.in_scs
    &&& b.input == a.input
    &&& b.same_ext(a)
    &&& b.core_need() <= a.core_need() + vstd::layout::size_of::<Undo>()
    &&& super::spec::marks_sorted(b.state.stack@, a.state.trail@.len() as int) ==> {
        &&& snaps(b.state.stack@, b.state.trail@, a.config()) == snaps(b.state.stack@, a.state.trail@, a.config())
        &&& super::spec::marks_sorted(b.state.stack@, b.state.trail@.len() as int)
    }
}

/// `assert::look_end`'s steps for `(*ACCEPT)` in a [`look_n_at`]
/// lookaround (VS-napl-acc), as `assert::lemma_accept_ended` takes a
/// positive group lookaround's: from `a`, `d` once the match start is put
/// back, `n` once the end is recorded as inspected, and `b` with the stack
/// cut to below the lookaround's frame `i` and the outer lookaround put
/// back ([`closed_n`]), back where it was entered and going on past its
/// `LookEnd`, as `assert::accept_ended` says.
pub(crate) proof fn lemma_accept_n_ended<'a, 's, U: CodeUnit>(
    a: &super::exec::Machine<'a, 's, U>,
    d: &super::exec::Machine<'a, 's, U>,
    n: &super::exec::Machine<'a, 's, U>,
    b: &super::exec::Machine<'a, 's, U>,
    i: int,
    pc: u32,
    pos: usize,
    trail: usize,
)
    requires
        super::assert::top_group(a.state.stack@, i, true),
        a.state.stack@[i] matches Frame::Group { pc: p, pos: q, trail: t, .. } && p == pc && q == pos && t == trail,
        look_n_at(*a.prog, pc as int),
        napl_prog(*a.prog),
        napl_prog(*a.prog) && super::spec::accept_at(*a.prog, a.pc as int) ==> accept_above(
            *a.prog,
            a.state.stack@,
            i,
            pc as int,
            a.pc as int,
        ),
        b.pos == pos,
        trail + 1 < a.state.trail@.len() && a.state.trail@[trail as int] is Start && super::assert::start_put(
            a,
            d,
            trail as int,
            false,
        ),
        n.state.stack@ == d.state.stack@ && n.state.trail@ == d.state.trail@ && n.state.regs@ == d.state.regs@
            && n.state.slots@ == d.state.slots@ && n.state.start == d.state.start && n.state.mark == d.state.mark
            && *n.budget == *d.budget && n.pushed == d.pushed && n.pc == d.pc && super::assert::group_kept(d, n)
            && n.core_need() == d.core_need() && n.same_ext(d),
        b.state.stack@ == n.state.stack@.subrange(0, i) && b.pc == n.pc && *b.budget == *n.budget && b.pushed == n.pushed
            && closed_n(n, b) && super::assert::group_kept(n, b),
    ensures
        super::assert::accept_ended(
            a,
            b,
            Ok::<super::exec::Step, i32>(super::exec::Step::Goto((a.prog.insts@[pc as int]->end + 1) as usize)),
        ),
{
    super::assert::lemma_top_group(a.state.stack@, i, true);
    reveal(super::assert::accept_ended);
    reveal(super::assert::start_put);
    reveal(super::exec::Machine::snaps_kept);
    lemma_look_n_apart(*a.prog, pc as int);
    let s = a.state.stack@;
    assert(b.state.stack@ =~= s.subrange(0, i));
    assert(b.config().regs =~= n.config().regs);
    assert(b.config().slots =~= n.config().slots);
    assert(n.config().regs =~= d.config().regs);
    assert(n.config().slots =~= d.config().slots);
    assert(d.config().regs =~= a.config().regs);
    assert(d.config().slots =~= a.config().slots);
    assert(super::assert::accept_look_to(*a.prog, pc as int) == a.prog.insts@[pc as int]->end as int + 1);
    if super::spec::marks_sorted(s, a.state.trail@.len() as int) {
        let tr = d.state.trail@;
        super::spec::lemma_snaps_cut(s, tr, d.config(), i);
        super::spec::lemma_snaps_cut(s, a.state.trail@, a.config(), i);
        super::spec::lemma_snaps_state(b.state.stack@, b.state.trail@, b.config(), n.config());
        super::spec::lemma_snaps_state(b.state.stack@, tr, n.config(), d.config());
    }
    assert(super::assert::top_group(s, i, true));
}

/// [`lemma_accept_n_step`], an example (testinput2 6196's shape,
/// `(*napla:(*ACCEPT))`): `LookStart; Jump; (*ACCEPT); LookEnd; Match`,
/// an [`acc_n`] program, with the mark pushed at `c` and a choice point
/// above it: the step goes on at the `Match` at `c`'s position and match
/// start, over the stack cut to empty. A `LookEnd` there instead would
/// keep the mark under a closed marker ([`lemma_napl_example`]).
pub(crate) proof fn lemma_accept_n_example<U>(prog: Program<U>, v: AttemptView<U>, c: Config, e: Config)
    requires
        prog.insts@ == seq![
            Inst::LookStart {
                look: super::prog::Look { kind: LookKind::Ahead, negated: false, atomic: false },
                end: 3,
                cond_no: None,
            },
            Inst::Jump(2),
            Inst::Verb { verb: super::prog::Verb::Accept, name: None },
            Inst::LookEnd,
            Inst::Match,
        ],
        c.pc == 0,
        e.pc == 2,
    ensures
        look_n_at(prog, 0),
        lone_body(prog, 0),
        acc_n(prog),
        ({
            let st = seq![ChoiceC::Mark(c, MarkKind::Look), ChoiceC::At(moved(c, 1, c.pos))];
            super::spec::accept_step(prog, v, e, st) == GroupNext::Go(
                Config { pc: 4, pos: c.pos, start: c.start, ..e },
                Seq::<ChoiceC>::empty(),
            )
        }),
{
    assert(!look1_at(prog, 0));
    assert(look_n_at(prog, 0));
    assert(super::spec::look_encl(prog, 0, 2));
    assert forall|k: int| #[trigger] super::spec::accept_at(prog, k) implies acc_n_at(prog, k) by {
        assert(k == 2);
        assert forall|s: int| #[trigger] super::spec::look_encl(prog, s, k) implies look_n_at(prog, s) && lone_body(prog, s) by {
            assert(s == 0);
        }
    }
    let st = seq![ChoiceC::Mark(c, MarkKind::Look), ChoiceC::At(moved(c, 1, c.pos))];
    reveal_with_fuel(top_mark, 3);
    assert(st.drop_last() =~= seq![ChoiceC::Mark(c, MarkKind::Look)]);
    assert(top_mark(st, true) == 0);
    assert forall|i: int| 0 <= i < st.len() implies !(#[trigger] st[i] is Rec) by {}
    lemma_accept_n_step(prog, v, e, st);
    assert(st.subrange(0, 0) =~= Seq::<ChoiceC>::empty());
}

/// What the `LookStart` at `a.pc` of a UTF non-atomic lookbehind of
/// length `max` above zero does from `a` (N-lb-w, #2402), the machine's
/// side of [`napl_step`]'s `spec_lbu::behind_u` arm: the VM's walk back
/// of `max` characters (`spec::back_from`, `assert::step_back`); with all
/// of them taken it opens the lookaround within two steps' worth, as
/// `assert::napl_started` says outside UTF mode, and goes on into its
/// body where the walk ended, else it fails at once, a step's worth.
/// `spec_lbu::look_u_started` with `napl_started`'s fuel and exit.
/// `assert::napl_started`'s arm for it; opaque, as that is revealed
/// wherever a proof cases on a `LookStart`.
#[verifier::opaque]
pub(crate) open spec fn napl_u_started<'a, 's, U: CodeUnit>(
    a: &super::exec::Machine<'a, 's, U>,
    b: &super::exec::Machine<'a, 's, U>,
    r: Result<super::exec::Step, i32>,
    max: u32,
) -> bool {
    let (start, chars) = super::spec::back_from(*a.prog, super::exec::view_c(a), a.pos as int, max as int);
    if chars == max as int {
        &&& r == Ok::<super::exec::Step, i32>(super::exec::Step::Next)
        &&& super::assert::look_opened(a, b, a.pc as int, a.pos as int)
        &&& b.pos == start
        &&& b.within(a, 2)
    } else {
        &&& b.step_charged_np(a)
        &&& super::assert::look1_kept(a, b)
        &&& r == Ok::<super::exec::Step, i32>(super::exec::Step::Fail)
    }
}

} // verus!
