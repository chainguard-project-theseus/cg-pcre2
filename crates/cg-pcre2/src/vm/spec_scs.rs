//! `(*scan_substring:(list)...)` (`(*scs:...)`) in the state model (VS-scs,
//! #1851; proof and spec only).
//!
//! The compiler emits a scan_substring as a non-atomic positive lookaround
//! (compile/adv.rs), whose body the VM runs over the subject cut at the end
//! of the first set group of the list, from that group's start, with
//! `PCRE2_NOTEOL` off (`assert::look_scan`). The VM keeps the view it runs
//! over in the machine (`Machine::input`), and puts it back from restore
//! frames (`assert::LookFrame::Scs`); the state model does the same:
//! `spec::vm_run_cv`'s view is the one in force, and
//!
//! - the `LookStart` of a [`scs_at`] lookaround with a set group goes on
//!   into its body at the group's start with the view cut at the group's
//!   end ([`cut_scs`]), pushing its mark and a restore marker
//!   ([`restore_mark`]) that holds the view it leaves (`look_scan`'s open
//!   frame and outer restore frame); with no group of the list set it
//!   backtracks, as a positive assertion that fails;
//! - its `LookEnd` goes on past it at the mark's position with the outer
//!   view's subject but `NOTEOL` off (#153: upstream's `OP_KET` does not
//!   put `PCRE2_NOTEOL` back), keeping the body's choice points, and
//!   pushes a restore marker for the scanned view and the closed marker
//!   (`spec_napl::closed_mark`) over them, as `assert::reclose_scs` does;
//! - backtracking onto a restore marker puts its view back
//!   ([`back_view`]), as `assert::backtrack` does with `restore_subject`.
//!
//! A restore marker is a lookaround's mark at instruction -2 (`NOTEOL`
//! off) or -3 (on), its position the subject length it puts back; no
//! program has such an instruction, and a closed marker is at -1, so no
//! existing rule reads one as a lookaround's or as a closed marker.
//! [`scs_step`] runs these where `spec_napl::napl_step` is `Stuck`.

#[cfg(verus_keep_ghost)]
use super::prog::{Inst, LookKind, Program};
#[cfg(verus_keep_ghost)]
use super::spec::{
    AttemptView, ChoiceC, Config, MarkKind, look_g_at, look1_at, moved, no_accept, no_look_c,
    no_recurse, ref_in, ref_span_c, rv_verbs, snap,
};
#[cfg(verus_keep_ghost)]
use super::spec_napl::{closed_mark, look_n_at, top_open};
#[cfg(verus_keep_ghost)]
use super::stack::{Frame, GroupKind};
#[cfg(verus_keep_ghost)]
use super::witness::wt_prog;
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::CodeUnit;
use vstd::prelude::*;

verus! {

// ---- The lookarounds ----

/// A scan_substring the state model runs (VS-scs): at `pc`, a `LookStart`
/// of kind `ScanSubstring`, neither atomic nor negative and no condition's
/// (the compiler makes no other), whose `LookEnd` is past it.
pub(crate) open spec fn scs_at<U>(prog: Program<U>, pc: int) -> bool {
    &&& 0 <= pc < prog.insts@.len()
    &&& match prog.insts@[pc] {
        Inst::LookStart { look, end, cond_no } => cond_no is None && !look.atomic && !look.negated && pc < end
            < prog.insts@.len() && prog.insts@[end as int] is LookEnd && look.kind is ScanSubstring,
        _ => false,
    }
}

/// The list a [`scs_at`] lookaround scans (its `LookStart`'s).
pub(crate) open spec fn scs_list<U>(prog: Program<U>, pc: int) -> int {
    match prog.insts@[pc] {
        Inst::LookStart { look, .. } => match look.kind {
            LookKind::ScanSubstring { list } => list as int,
            _ => -1,
        },
        _ => -1,
    }
}

/// [`scs_at`], opaque (VS-scs): what the VM's step (`assert::look_start_step`,
/// `Machine::step`) and the run's fuel (`exec::turn_u`) read of an
/// instruction, so that they do not unfold it at every step.
#[verifier::opaque]
pub(crate) open spec fn scs_hid<U>(prog: Program<U>, pc: int) -> bool {
    scs_at(prog, pc)
}

/// What [`scs_hid`] says of the instruction at `pc`: a `LookStart` that is
/// no other kind's.
pub(crate) proof fn lemma_scs_hid<U>(prog: Program<U>, pc: int)
    ensures
        scs_hid(prog, pc) ==> 0 <= pc < prog.insts@.len() && prog.insts@[pc] is LookStart && scs_at(prog, pc),
        scs_hid(prog, pc) ==> !look_g_at(prog, pc) && !super::spec::look_c_at(prog, pc) && !look1_at(prog, pc) && !look_n_at(
            prog,
            pc,
        ),
{
    reveal(scs_hid);
    if scs_at(prog, pc) {
        lemma_scs_apart(prog, pc);
    }
}

/// No [`scs_at`] lookaround is a `spec::look_g_at` one, a one-step one, a
/// condition's or a `spec_napl::look_n_at` one.
pub(crate) proof fn lemma_scs_apart<U>(prog: Program<U>, pc: int)
    requires
        scs_at(prog, pc),
    ensures
        !look_g_at(prog, pc),
        !look1_at(prog, pc),
        !super::spec::look_c_at(prog, pc),
        !super::spec::look_gc_at(prog, pc),
        !look_n_at(prog, pc),
        prog.insts@[pc] is LookStart,
        0 <= scs_list(prog, pc),
{
}

/// The instruction at `pc` is the `LookEnd` of a `spec::look_g_at`
/// lookaround (#2108): a group's, which the state model ends in one
/// step (`spec::group_step`, `spec_napl::napl_step`), not a
/// scan_substring's.
pub(crate) open spec fn g_end<U>(prog: Program<U>, pc: int) -> bool {
    exists|j: int| #[trigger] look_g_at(prog, j) && prog.insts@[j]->end as int == pc
}

/// In a [`scs_prog`] program, whose bodies are closed
/// (`witness::wt_prog`), a [`g_end`] ends no [`scs_at`] lookaround: two
/// lookarounds with one `LookEnd` would each be in the other's body,
/// which ends past it.
pub(crate) proof fn lemma_g_end_not_scs<U>(prog: Program<U>, m: int, pc: int)
    requires
        scs_prog(prog),
        g_end(prog, pc),
        scs_at(prog, m),
        prog.insts@[m]->end as int == pc,
    ensures
        false,
{
    lemma_scs_prog(prog);
    let j = choose|j: int| #[trigger] look_g_at(prog, j) && prog.insts@[j]->end as int == pc;
    lemma_scs_apart(prog, m);
    assert(j != m);
    let n = prog.insts@.len() as int;
    assert(0 <= j < n && 0 <= m < n);
    assert(super::witness::plain_look(prog.insts@[j]));
    assert(super::witness::plain_look(prog.insts@[m]));
    assert(super::witness::body_end(prog.insts@[j]) == pc);
    assert(super::witness::body_end(prog.insts@[m]) == pc);
    super::witness::lemma_wt_closed(&prog);
    if m < j {
        assert(super::witness::in_body(&prog, m, j));
        assert(super::witness::body_end(prog.insts@[j]) < super::witness::body_end(prog.insts@[m]));
    } else {
        assert(super::witness::in_body(&prog, j, m));
        assert(super::witness::body_end(prog.insts@[m]) < super::witness::body_end(prog.insts@[j]));
    }
}

/// At a [`g_end`] of a [`scs_prog`] program, [`scs_step`] is `Stuck`
/// (#2108): the `LookEnd` ends a group lookaround, which
/// `spec::group_step` or `spec_napl::napl_step` ends.
pub(crate) proof fn lemma_scs_g_end<U>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>)
    requires
        scs_prog(prog),
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] is LookEnd,
        g_end(prog, c.pc),
    ensures
        scs_step(prog, v, c, stack) is Stuck,
{
    reveal(scs_step);
    let t = top_open(stack, true);
    if 0 <= t && t + 1 < stack.len() && is_restore(stack[t + 1]) {
        if let ChoiceC::Mark(m, _) = stack[t] {
            if scs_at(prog, m.pc) && prog.insts@[m.pc]->end as int == c.pc {
                lemma_g_end_not_scs(prog, m.pc, c.pc);
            }
        }
    }
}

/// `prog` has no [`scs_at`] lookaround.
pub(crate) open spec fn no_scs<U>(prog: Program<U>) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() ==> !#[trigger] scs_at(prog, k)
}

/// The programs whose [`scs_at`] lookarounds `spec::specified_cv` admits
/// (VS-scs), as `spec_napl::napl_prog` does its own: ones with one, that
/// the VM's witness invariant covers (`witness::wt_prog`), with no
/// recursion, no assertion condition, only the unnamed verbs
/// `spec::rv_verbs` admits (#2122; before it, no unnamed verb), which no
/// lookaround's mark stops ([`lemma_scs_boundary`]), no `(*ACCEPT)`,
/// named or not ([`no_accept_any`]), no negative `spec::look_g_at`
/// lookaround (a positive one is admitted, #2108: its `LookEnd` is a
/// [`g_end`], which ends it as `spec::group_step` does, so that the VM's
/// other `LookEnd`s over the frames end only scan_substrings' ones) and
/// no `spec_napl::look_n_at` one. One-step lookarounds
/// (`spec::look1_at`) are admitted: the VM decides one in its step in a
/// scanned group too (`assert::look1_on`), a lookahead since #2047 and a
/// lookbehind since #2108. A lookahead's body reads the view in force,
/// the scanned group's cut ([`cut_scs`]), as the VM's `simple_ahead`
/// reads the machine's cut subject; a lookbehind's reads the units
/// before the position, above the floor, which the cut keeps, as
/// `simple_behind` does (PCRE2's `OP_ASSERTBACK` under `OP_ASSERT_SCS`
/// reads back from the subject's start). Opaque, as `napl_prog` is.
#[verifier::opaque]
pub(crate) open spec fn scs_prog<U>(prog: Program<U>) -> bool {
    &&& !no_scs(prog)
    &&& wt_prog(&prog)
    &&& no_recurse(prog)
    &&& no_look_c(prog)
    &&& rv_verbs(prog)
    &&& no_accept(prog)
    &&& super::spec_napl::pos_look_g(prog)
    &&& super::spec_napl::no_napl(prog)
    &&& no_accept_any(prog)
}

/// What [`scs_prog`] says.
pub(crate) proof fn lemma_scs_prog<U>(prog: Program<U>)
    requires
        scs_prog(prog),
    ensures
        !no_scs(prog),
        wt_prog(&prog),
        no_recurse(prog),
        no_look_c(prog),
        rv_verbs(prog),
        no_accept(prog),
        super::spec_napl::pos_look_g(prog),
        super::spec_napl::no_napl(prog),
        no_accept_any(prog),
{
    reveal(scs_prog);
}

/// A verb of a [`scs_prog`] program has no boundary over any stack
/// (#2122), as `spec_napl::lemma_napl_boundary` says of a non-atomic
/// lookaround's: it is one `spec::rv_verb` admits, outside every negative
/// lookaround and assertion condition (a `(*THEN)` outside every
/// lookaround, with no `ThenBranch` marker), in a program with no
/// recursion. A scan_substring's mark is neither negative nor a
/// condition's, and a restore marker's or a closed marker's instruction
/// is negative, so its lookaround encloses nothing (`spec::look_encl`).
/// Backtracking onto it ends the attempt with its outcome
/// (`spec::verb_end`), in the VM, the state model and native code alike.
pub(crate) proof fn lemma_scs_boundary<U>(prog: Program<U>, stack: Seq<ChoiceC>, pc: int, ends: nat)
    requires
        scs_prog(prog),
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
    reveal(scs_prog);
    assert(super::spec::rv_verb(prog, pc));
    super::spec::lemma_rec_open_nr(prog, stack, 0);
    if super::spec::verb_kind(prog, pc) == Some(super::spec::VerbKind::Then) {
        super::spec::lemma_rv_vb_then(prog, stack, pc, ends, 1);
    } else {
        super::spec::lemma_rv_vb(prog, stack, pc, ends, 1);
    }
}

/// `prog` has no `(*ACCEPT)`, named or not (`witness::is_accept`): a
/// named one is no `spec::accept_at` one, and [`scs_prog`] leaves both
/// out (VS-scs).
pub(crate) open spec fn no_accept_any<U>(prog: Program<U>) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() ==> !#[trigger] super::witness::is_accept(prog.insts@[k])
}

/// `i` is a lookahead's `LookStart`.
pub(crate) open spec fn ahead_inst(i: Inst) -> bool {
    i matches Inst::LookStart { look, .. } && look.kind is Ahead
}

/// `i` is an unnamed `(*COMMIT)`, `(*PRUNE)` or `(*SKIP)` (BT-look-verb-u,
/// #2426): the verbs [`scs_prog`] and `spec_napl::napl_prog` admit with no
/// recursion (`spec::rv_verb` with no `(*THEN)`), whose boundary over any
/// stack of such a program is -1 ([`lemma_scs_boundary`],
/// `spec_napl::lemma_napl_boundary`).
pub(crate) open spec fn cps_inst(i: Inst) -> bool {
    i matches Inst::Verb { verb, name } && name is None && (verb is Commit || verb is Prune || verb is Skip)
}

/// Every verb of `prog` is a [`cps_inst`] one outside every negative
/// lookaround and assertion condition (`spec::rv_free`), as [`scs_prog`]
/// and `spec_napl::napl_prog` admit with no recursion (BT-look-verb-u,
/// #2426): no `(*THEN)` or its markers, no `(*MARK)`, no named verb and
/// no `(*ACCEPT)`. What UTF mode's scan_substrings ([`scs_u`]) and
/// non-atomic lookarounds (`bt::utf_looks`) admit beside them, in place
/// of `spec_vlb::no_verb_any`. With no recursion such a verb's boundary
/// is -1 over every stack (`spec::lemma_rv_vb`).
pub(crate) open spec fn verbs_cps_only<U>(prog: Program<U>) -> bool {
    forall|k: int|
        0 <= k < prog.insts@.len() ==> (#[trigger] prog.insts@[k] is Verb ==> cps_inst(prog.insts@[k])
            && super::spec::rv_free(prog, k))
}

/// [`verbs_cps_only`], computed.
pub(crate) fn verbs_cps_only_x<U>(p: &super::prog::Program<U>) -> (r: bool)
    ensures
        r == verbs_cps_only(*p),
{
    let mut k = 0;
    while k < p.insts.len()
        invariant
            k <= p.insts@.len(),
            forall|j: int|
                0 <= j < k ==> (#[trigger] p.insts@[j] is Verb ==> cps_inst(p.insts@[j]) && super::spec::rv_free(*p, j)),
        decreases p.insts@.len() - k,
    {
        let bad = match &p.insts[k] {
            super::prog::Inst::Verb { verb, name } => name.is_some() || !matches!(
                verb,
                super::prog::Verb::Commit | super::prog::Verb::Prune | super::prog::Verb::Skip
            ) || !crate::linear::native::btrecurse::rv_free_x(p, k),
            _ => false,
        };
        if bad {
            return false;
        }
        k += 1;
    }
    true
}

/// BT-scs-u route (#2380): in UTF mode, every verb an unnamed `(*COMMIT)`,
/// `(*PRUNE)` or `(*SKIP)` ([`verbs_cps_only`], BT-look-verb-u, #2426;
/// before it, no verb of any kind). True outside UTF mode. Since BT-scs-lbg (#2396) a positive
/// group lookbehind is admitted too: its start keeps x1 under the bail
/// class, the wide guard's too (`btgroup::lemma_behind_step_w`). Opaque,
/// as `spec_napl::napl_u` is: `btsim::bt_code_u` carries it.
#[verifier::opaque]
pub(crate) open spec fn scs_u<U>(prog: Program<U>) -> bool {
    prog.utf ==> verbs_cps_only(prog)
}

/// A [`scs_prog`] program whose lookbehinds read alike in both modes
/// (`spec_napl::napl_u`) is one outside UTF mode too (BT-scs-u route,
/// #2380): the rest of [`scs_prog`] reads the instructions only. Of any
/// `q` with `p`'s instructions outside UTF mode (`btsim::nonutf(p)` is
/// one), as `spec_napl::lemma_napl_u_nonutf` says of `napl_prog`.
pub(crate) proof fn lemma_scs_u_nonutf<U>(p: Program<U>, q: Program<U>)
    requires
        scs_prog(p),
        super::spec_napl::napl_u(p),
        p.insts == q.insts,
        !q.utf,
    ensures
        scs_prog(q),
        super::spec_napl::napl_u(q),
        scs_u(q),
{
    reveal(super::spec_napl::napl_u);
    reveal(scs_u);
    lemma_scs_prog(p);
    assert(q.insts@ == p.insts@);
    let k0 = choose|k: int| 0 <= k < p.insts@.len() && #[trigger] scs_at(p, k);
    assert(scs_at(q, k0));
    assert(!no_scs(q));
    reveal(wt_prog);
    assert forall|s: int, k: int| #[trigger] super::witness::in_body(&q, s, k) == super::witness::in_body(&p, s, k) by {
    }
    assert forall|k: int, t: int| #[trigger] super::witness::succ(&q, k, t) == super::witness::succ(&p, k, t) by {
    }
    assert(super::witness::bodies_closed(&q));
    assert(wt_prog(&q));
    assert(no_recurse(q));
    assert forall|k: int| 0 <= k < q.insts@.len() implies !#[trigger] super::spec::look_c_at(q, k) by {
        super::spec_napl::lemma_napl_u_same(p, q, k);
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
    assert forall|k: int| 0 <= k < q.insts@.len() implies !#[trigger] super::spec::accept_at(q, k) by {
        assert(!super::spec::accept_at(p, k));
    }
    assert(no_accept(q));
    assert forall|k: int| 0 <= k < q.insts@.len() && #[trigger] look_g_at(q, k) implies !q.insts@[k]->look.negated by {
        super::spec_napl::lemma_napl_u_same(p, q, k);
    }
    assert(super::spec_napl::pos_look_g(q));
    assert forall|k: int| 0 <= k < q.insts@.len() implies !look_n_at(q, k) && !super::spec_vlb::look_v_at(q, k) by {
        super::spec_napl::lemma_napl_u_same(p, q, k);
        assert(!look_n_at(p, k) && !super::spec_vlb::look_v_at(p, k));
    }
    assert(super::spec_napl::no_napl(q));
    assert(no_accept_any(q));
    reveal(scs_prog);
}

/// A program with an `(*ACCEPT)` (named or not), an assertion condition
/// or a negative group or a non-atomic lookaround at `pc` (a positive
/// group lookaround is admitted since #2108 item 2), or a verb at `pc` and a
/// recursion, is no [`scs_prog`] one (an unnamed verb with no recursion
/// is, #2122: [`lemma_scs_boundary`]).
pub(crate) proof fn lemma_scs_not_at<U>(prog: Program<U>, pc: int)
    requires
        super::spec::verb_kind(prog, pc) is Some && !no_recurse(prog) || super::spec::accept_at(prog, pc)
            || super::spec::look_c_at(prog, pc) || (look_g_at(prog, pc) && prog.insts@[pc]->look.negated)
            || look_n_at(prog, pc) || (0
            <= pc < prog.insts@.len() && super::witness::is_accept(prog.insts@[pc])),
    ensures
        !scs_prog(prog),
{
    reveal(scs_prog);
    if 0 <= pc < prog.insts@.len() && super::witness::is_accept(prog.insts@[pc]) {
        assert(!no_accept_any(prog));
    }
}

/// A program whose lookarounds the VM's `LookEnd` ends through `open_look`
/// (VS-napl's `spec_napl::napl_prog`, VS-scs's [`scs_prog`]): one whose
/// `assert::look_end` the state model reads only where the witness
/// invariant covers it (`Machine::covered`).
pub(crate) open spec fn nc_prog<U>(prog: Program<U>) -> bool {
    super::spec_napl::napl_prog(prog) || scs_prog(prog)
}
/// A machine frame of a [`scs_prog`] program's scan_substring (VS-scs):
/// the open frame (`aux` 0) of a [`scs_at`] lookaround at `pc`, a closed
/// frame (`aux` 1) or a restore frame (`assert::scs_frame`), as
/// `assert::look_scan` and `assert::reclose_scs` push them (their
/// snapshots name no instruction, `spec_scs::scs_mark`): what
/// `assert::frames_g` admits besides the frames of the other groups the
/// state model runs.
pub(crate) open spec fn scs_frame_ok<U>(prog: Program<U>, pc: int, aux: usize) -> bool {
    &&& scs_prog(prog)
    &&& aux == 0 && scs_at(prog, pc) || aux == 1 || super::assert::scs_frame(aux)
}

/// A scan_substring's frame ([`scs_frame_ok`]) in a program that sets no
/// mark (`spec::no_mark`, #2122): what `verbs::verb_frames` admits of
/// them, as the run with marks' programs have none
/// (`spec::lemma_specified_cv_cm`).
pub(crate) open spec fn scs_vframe<U>(prog: Program<U>, pc: int, aux: usize) -> bool {
    scs_frame_ok(prog, pc, aux) && super::spec::no_mark(prog)
}

/// The machine's stack `s` holds no variable-length lookbehind's retry
/// frame (`aux` from `assert::RETRY` up, #2122): the frames whose
/// backtracking may meet a limit (`assert::backtrack`), which
/// `verbs::unwind` drops past only where they are none.
pub(crate) open spec fn no_retry(s: Seq<Frame>) -> bool {
    forall|i: int|
        0 <= i < s.len() ==> !(#[trigger] s[i] matches Frame::Group { kind, aux, .. } && kind == GroupKind::Look
            && super::assert::RETRY <= aux)
}

/// Frames the verbs scan (`verbs::verb_frames`) hold no retry frame, and
/// a restore frame only in a [`scs_prog`] program that sets no mark
/// (#2122): there every verb's boundary is -1 ([`lemma_scs_boundary`]).
pub(crate) proof fn lemma_verb_frames_rs<U>(prog: Program<U>, s: Seq<Frame>)
    requires
        super::verbs::verb_frames(prog, s),
    ensures
        no_retry(s),
        !no_rs_frames(s) ==> scs_prog(prog) && super::spec::no_mark(prog) && no_recurse(prog) && rv_verbs(prog),
{
    assert forall|i: int| 0 <= i < s.len() implies !(#[trigger] s[i] matches Frame::Group { kind, aux, .. } && kind
        == GroupKind::Look && super::assert::RETRY <= aux) by {
        assert(super::spec::snap_mark(s[i]) is Some);
    }
    if !no_rs_frames(s) {
        let i = choose|i: int|
            0 <= i < s.len() && (#[trigger] s[i] matches Frame::Group { kind, aux, .. } && kind == GroupKind::Look
                && super::assert::SCS <= aux);
        assert(super::spec::snap_mark(s[i]) is Some);
        lemma_scs_prog(prog);
    }
}

/// [`no_retry`] of a stack is of its prefixes.
pub(crate) proof fn lemma_no_retry_sub(s: Seq<Frame>, n: int)
    requires
        no_retry(s),
        0 <= n <= s.len(),
    ensures
        no_retry(s.subrange(0, n)),
        s.len() > 0 ==> no_retry(s.drop_last()),
{
    assert forall|i: int| 0 <= i < n implies !(#[trigger] s.subrange(0, n)[i] matches Frame::Group { kind, aux, .. } && kind
        == GroupKind::Look && super::assert::RETRY <= aux) by {
        assert(s.subrange(0, n)[i] == s[i]);
    }
    if s.len() > 0 {
        assert(s.drop_last() =~= s.subrange(0, s.len() - 1));
        assert forall|i: int| 0 <= i < s.len() - 1 implies !(#[trigger] s.drop_last()[i] matches Frame::Group { kind, aux, .. }
            && kind == GroupKind::Look && super::assert::RETRY <= aux) by {
            assert(s.drop_last()[i] == s[i]);
        }
    }
}

/// In a program that sets no mark, `verbs::frame_skip` finds no mark
/// (#2122): every `(*MARK:NAME)` sets one (`spec::mark_name`).
pub(crate) proof fn lemma_no_mark_skip<U: CodeUnit>(prog: Program<U>, s: Seq<Frame>, name: u32)
    requires
        super::spec::no_mark(prog),
    ensures
        !(super::verbs::frame_skip(prog, s, name) is Mark),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_no_mark_skip(prog, s.drop_last(), name);
        if let Frame::Group { kind: GroupKind::Verb, pc, .. } = s.last() {
            if super::spec::mark_only(prog, pc as int) is Some {
                assert(super::spec::mark_name(prog, pc as int) is Some);
            }
        }
    }
}

/// A program `spec::specified_cv` admits that is no [`scs_prog`] one has no
/// [`scs_at`] lookaround: `specified_cv` admits one only in such a program
/// (`spec::lemma_specified_cv_at`).
pub(crate) proof fn lemma_specified_no_scs<U>(prog: Program<U>)
    requires
        super::spec::specified_cv(prog),
        !scs_prog(prog),
    ensures
        no_scs(prog),
{
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !#[trigger] scs_at(prog, k) by {
        super::spec::lemma_specified_cv_at(prog, k);
        if scs_at(prog, k) {
            lemma_scs_apart(prog, k);
        }
    }
}

/// A program with no [`scs_at`] lookaround is no [`scs_prog`] one.
pub(crate) proof fn lemma_no_scs_prog<U>(prog: Program<U>)
    requires
        no_scs(prog),
    ensures
        !scs_prog(prog),
{
    reveal(scs_prog);
}

/// A [`scs_at`] lookaround `spec::specified_cv` admits (VS-scs): one of a
/// [`scs_prog`] program.
pub(crate) open spec fn scs_inst<U>(prog: Program<U>, i: int) -> bool {
    &&& scs_at(prog, i)
    &&& scs_prog(prog)
}

/// A lookaround's mark at `x` that is a [`scs_at`] lookaround's, a
/// restore marker ([`restore_pc`]) or a closed marker (instruction -1), in
/// a [`scs_prog`] program (VS-scs): what `spec::mark_ok` asks of such a
/// mark besides a `spec::look_gc_at` or `spec_napl::napl_mark` one's.
pub(crate) open spec fn scs_mark<U>(prog: Program<U>, x: Config) -> bool {
    &&& scs_prog(prog)
    &&& scs_at(prog, x.pc) || restore_pc(x.pc) || x.pc == -1
}

// ---- The scanned group ----

/// The span a [`scs_at`] lookaround over `groups` scans from `slots`, as
/// `assert::scanned_group` finds it: the span of the first group of
/// `groups` from `k` on whose slots are both set (`Some(Some(..))`), or
/// none (`Some(None)`) if no group is. `None` where a group before it has
/// no slots, which the VM refuses (`assert::group_span`'s error).
pub(crate) open spec fn scs_span(slots: Seq<Option<int>>, groups: Seq<u32>, k: int) -> Option<Option<(int, int)>>
    decreases groups.len() - k,
{
    if 0 <= k < groups.len() {
        if !ref_in(slots, groups[k] as int) {
            None
        } else if ref_span_c(slots, groups[k] as int) is Some {
            Some(ref_span_c(slots, groups[k] as int))
        } else {
            scs_span(slots, groups, k + 1)
        }
    } else {
        Some(None)
    }
}

/// The span the [`scs_at`] lookaround at `c.pc` scans from `c`
/// ([`scs_span`] over its list from the start); `None` for a list past
/// the program's.
pub(crate) open spec fn scs_span_at<U>(prog: Program<U>, c: Config) -> Option<Option<(int, int)>> {
    let l = scs_list(prog, c.pc);
    if 0 <= l < prog.lists@.len() {
        scs_span(c.slots, prog.lists@[l]@, 0)
    } else {
        None
    }
}

/// A span [`scs_span`] finds is a set group's, inside `slots`.
pub(crate) proof fn lemma_scs_span(slots: Seq<Option<int>>, groups: Seq<u32>, k: int)
    requires
        0 <= k,
    ensures
        scs_span(slots, groups, k) matches Some(Some((b, e))) ==> exists|j: int|
            k <= j < groups.len() && #[trigger] ref_span_c(slots, groups[j] as int) == Some((b, e)),
    decreases groups.len() - k,
{
    if 0 <= k < groups.len() && ref_in(slots, groups[k] as int) && ref_span_c(slots, groups[k] as int) is None {
        lemma_scs_span(slots, groups, k + 1);
    }
}

// ---- Restore markers and views ----

/// The instruction of a restore marker: -2 less `assert::Subject::bits`
/// (`NOTEOL` bit 0, a scanned group's view bit 1), so -2 to -5, below a
/// closed marker's -1. Every instruction below -1 counts, so that the
/// test is one comparison.
pub(crate) open spec fn restore_pc(pc: int) -> bool {
    pc < -1
}

/// The instruction of the restore marker of a view with `NOTEOL`
/// `noteol` that is a scanned group's or not (`in_scs`): -2 less
/// `assert::Subject::bits`.
pub(crate) open spec fn rs_pc(noteol: bool, in_scs: bool) -> int {
    -2 - (if noteol {
        1int
    } else {
        0int
    }) - (if in_scs {
        2int
    } else {
        0int
    })
}

/// The restore marker that puts back, on backtracking, the view whose
/// subject has length `len`, whose `NOTEOL` is `noteol` and which is a
/// scanned group's or not (`in_scs`) (VS-scs), with `c`'s state, as
/// `assert::look_scan` and `assert::reclose_scs` push a restore frame
/// whose `pos` is the subject length and whose `aux` holds the two bits.
pub(crate) open spec fn restore_mark(c: Config, len: int, noteol: bool, in_scs: bool) -> ChoiceC {
    ChoiceC::Mark(moved(c, rs_pc(noteol, in_scs), len), MarkKind::Look)
}

/// `ch` is a restore marker ([`restore_mark`]).
pub(crate) open spec fn is_restore(ch: ChoiceC) -> bool {
    ch matches ChoiceC::Mark(x, k) && k is Look && restore_pc(x.pc)
}

/// `stack` holds no restore marker: the stacks of a run that takes no
/// [`scs_step`], which the runs with no scan_substring arm (`spec::vm_run_c`,
/// `spec::vm_run_cs`) are related to `spec::vm_run_cv` over.
pub(crate) open spec fn no_rs(stack: Seq<ChoiceC>) -> bool {
    forall|i: int| 0 <= i < stack.len() ==> !#[trigger] is_restore(stack[i])
}

/// [`no_rs`] holds of an empty stack, and is kept by a push of a choice
/// point that is no restore marker, by dropping the top and by cutting the
/// stack.
pub(crate) proof fn lemma_no_rs(stack: Seq<ChoiceC>)
    ensures
        no_rs(Seq::<ChoiceC>::empty()),
        no_rs(stack) && stack.len() > 0 ==> no_rs(stack.drop_last()) && !is_restore(stack.last()),
        forall|i: int| 0 <= i <= stack.len() && no_rs(stack) ==> #[trigger] no_rs(stack.subrange(0, i)),
        forall|ch: ChoiceC| no_rs(stack) && !is_restore(ch) ==> #[trigger] no_rs(stack.push(ch)),
{
    if no_rs(stack) && stack.len() > 0 {
        let d = stack.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies !#[trigger] is_restore(d[i]) by {
            assert(d[i] == stack[i]);
        }
        assert(stack.last() == stack[stack.len() - 1]);
    }
    assert forall|i: int| 0 <= i <= stack.len() && no_rs(stack) implies #[trigger] no_rs(stack.subrange(0, i)) by {
        let s = stack.subrange(0, i);
        assert forall|j: int| 0 <= j < s.len() implies !#[trigger] is_restore(s[j]) by {
            assert(s[j] == stack[j]);
        }
    }
    assert forall|ch: ChoiceC| no_rs(stack) && !is_restore(ch) implies #[trigger] no_rs(stack.push(ch)) by {
        let s = stack.push(ch);
        assert forall|j: int| 0 <= j < s.len() implies !#[trigger] is_restore(s[j]) by {
            if j < stack.len() {
                assert(s[j] == stack[j]);
            } else {
                assert(s[j] == ch);
            }
        }
    }
}

/// A variable-length lookbehind's step and its retry (VS-vlb) keep
/// [`no_rs`]: they push a lookaround's mark at an instruction and a retry,
/// or drop or cut the stack, and push no restore marker.
pub(crate) proof fn lemma_vlb_no_rs<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, x: Config, left: int)
    requires
        no_rs(stack),
    ensures
        super::spec_vlb::vlb_step(prog, v, c, stack) matches super::spec::GroupNext::Go(_, st) ==> no_rs(st),
        super::spec_vlb::vlb_step(prog, v, c, stack) matches super::spec::GroupNext::Back(st) ==> no_rs(st),
        super::spec_vlb::retry_step(prog, v, x, left, stack) matches super::spec::GroupNext::Go(_, st) ==> no_rs(st),
        super::spec_vlb::retry_step(prog, v, x, left, stack) matches super::spec::GroupNext::Back(st) ==> no_rs(st),
{
    reveal(super::spec_vlb::vlb_step);
    lemma_no_rs(stack);
    // A mark is pushed only at a lookbehind's `LookStart`, an instruction
    // (VS-vlb part 2: a retry's `pc` is below every instruction's).
    if super::spec_vlb::look_v_at(prog, c.pc) {
        let mk = ChoiceC::Mark(c, MarkKind::Look);
        assert(!is_restore(mk));
        let s1 = stack.push(mk);
        lemma_no_rs(s1);
    }
    assert forall|y: Config, st: int, l: int| !#[trigger] is_restore(super::spec_vlb::retry_c(y, st, l)) by {}
    assert forall|s: Seq<ChoiceC>, y: Config, st: int, l: int| no_rs(s) implies #[trigger] no_rs(super::spec_vlb::push_retry(s, y, st, l)) by {
        lemma_no_rs(s);
    }
    reveal(super::spec_vlb::retry_step);
    // The retry: the stack below, or a retry pushed on it.
    let rc = super::spec_vlb::retry_c(x, x.pos + 1, left - 1);
    assert(!is_restore(rc));
    lemma_no_rs(stack);
    if left - 1 > 0 {
        assert(super::spec_vlb::push_retry(stack, x, x.pos + 1, left - 1) == stack.push(rc));
    } else {
        assert(super::spec_vlb::push_retry(stack, x, x.pos + 1, left - 1) == stack);
    }
}

/// The view a [`scs_at`] lookaround's body runs over (VS-scs): `v`'s
/// subject cut at the scanned group's end `to`, with `NOTEOL` off, a
/// scanned group's, so its true end is `to` (`Machine::true_end_spec`), as
/// `assert::look_scan` sets the machine's input. The rest of the view
/// (the whole subject, the floor, the attempt's end) is `v`'s.
pub(crate) open spec fn cut_scs<U>(v: AttemptView<U>, to: int) -> AttemptView<U> {
    AttemptView { s: v.whole.subrange(0, to), noteol: false, in_scs: true, true_end: to, ..v }
}

/// The view a restore marker at `x` puts back over `v` (VS-scs), as
/// `assert::restore_subject` does: the subject of length `x.pos`, the
/// `NOTEOL` and the scanned group's bit its instruction holds
/// ([`rs_pc`]), and the true end that bit gives (`Machine::true_end_spec`:
/// the subject's end in a scanned group, the whole subject's outside).
pub(crate) open spec fn rs_view<U>(v: AttemptView<U>, x: Config) -> AttemptView<U> {
    let in_scs = x.pc < -3;
    AttemptView {
        s: v.whole.subrange(0, x.pos),
        noteol: x.pc == -3 || x.pc == -5,
        in_scs,
        true_end: if in_scs {
            x.pos
        } else {
            v.whole.len() as int
        },
        ..v
    }
}

/// The view backtracking onto the choice point `ch` leaves in force
/// (VS-scs): for a restore marker ([`is_restore`]), [`rs_view`]; for any
/// other choice point, `v`. Opaque, so that the runs that unfold a mark's
/// pop do not case on it; [`lemma_back_view`] reads `v` for a choice point
/// that is no restore marker (an atomic group's mark, or a lookaround's
/// at an instruction of the program or -1).
#[verifier::opaque]
pub(crate) open spec fn back_view<U>(v: AttemptView<U>, ch: ChoiceC) -> AttemptView<U> {
    if is_restore(ch) {
        rs_view(v, snap(ch))
    } else {
        v
    }
}

/// [`back_view`] of a choice point that is no restore marker is the view
/// in force.
pub(crate) proof fn lemma_back_view<U>(v: AttemptView<U>, ch: ChoiceC)
    requires
        !is_restore(ch),
    ensures
        back_view(v, ch) == v,
{
    reveal(back_view);
}

/// The view the restore marker `restore_mark(c, len, noteol, in_scs)`
/// puts back is the subject of length `len` with `NOTEOL` `noteol`, a
/// scanned group's if `in_scs`.
pub(crate) proof fn lemma_back_restore<U>(v: AttemptView<U>, c: Config, len: int, noteol: bool, in_scs: bool)
    ensures
        is_restore(restore_mark(c, len, noteol, in_scs)),
        back_view(v, restore_mark(c, len, noteol, in_scs)) == (AttemptView {
            s: v.whole.subrange(0, len),
            noteol,
            in_scs,
            true_end: if in_scs {
                len
            } else {
                v.whole.len() as int
            },
            ..v
        }),
{
    reveal(back_view);
}

// ---- The step ----

/// What [`scs_step`] does from a state: go on with a view, a state and a
/// stack, backtrack onto a stack, or leave what it covers.
#[allow(dead_code)]
pub(crate) ghost enum ScsNext<U> {
    Go(super::spec::AttemptView<U>, super::spec::Config, Seq<super::spec::ChoiceC>),
    Back(Seq<super::spec::ChoiceC>),
    Stuck,
}

/// A scan_substring's step from `c` over the view `v` (VS-scs), where
/// `spec_napl::napl_step` is `Stuck`:
///
/// - the `LookStart` of a [`scs_at`] lookaround whose list has no set
///   group backtracks, as the assertion fails at once (`assert::look_scan`'s
///   `verdict`). With one, from `from` to `to`, inside the attempt
///   (`AttemptView::end`) and at or above the floor (SW1, SW2; otherwise the VM
///   refuses it), it pushes its mark and the restore marker of `v`, and
///   goes on into the body at `from` over [`cut_scs`]`(v, to)`;
/// - a `LookEnd` whose `spec_napl::top_open` search finds the mark of a
///   [`scs_at`] lookaround, which the `LookEnd` ends, passing over the
///   restore marker its `LookStart` pushed just above it, keeps the
///   stack, pushes the restore marker of `v` with `NOTEOL` off as a
///   scanned group's and the closed marker over it, and goes on past
///   the `LookEnd` at the mark's position, with the state kept, over the
///   view the restore marker puts back ([`rs_view`]) with `NOTEOL` off
///   (#153), as
///   `assert::look_end` does with `restore_subject`, `reclose_scs` and
///   `verdict`.
///
/// Opaque: the runs that meet none of these ([`no_scs`]) take it as
/// `Stuck` ([`lemma_scs_stuck`]).
#[verifier::opaque]
pub(crate) open spec fn scs_step<U>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>) -> ScsNext<U> {
    match prog.insts@[c.pc] {
        Inst::LookStart { .. } => if scs_at(prog, c.pc) {
            match scs_span_at(prog, c) {
                Some(None) => ScsNext::Back(stack),
                Some(Some((from, to))) => if v.floor <= from <= to <= v.end && to <= v.whole.len() {
                    ScsNext::Go(
                        cut_scs(v, to),
                        moved(c, c.pc + 1, from),
                        stack.push(ChoiceC::Mark(c, MarkKind::Look)).push(restore_mark(c, v.s.len() as int, v.noteol, v.in_scs)),
                    )
                } else {
                    ScsNext::Stuck
                },
                None => ScsNext::Stuck,
            }
        } else {
            ScsNext::Stuck
        },
        Inst::LookEnd => {
            // The search passes over the restore marker the `LookStart`
            // pushed just above the lookaround's mark (`spec::passed`).
            let t = top_open(stack, true);
            if 0 <= t && t + 1 < stack.len() && is_restore(stack[t + 1]) {
                match stack[t] {
                    ChoiceC::Mark(m, _) => if scs_at(prog, m.pc) && prog.insts@[m.pc]->end as int == c.pc {
                        ScsNext::Go(
                            AttemptView { noteol: false, ..back_view(v, stack[t + 1]) },
                            moved(c, c.pc + 1, m.pos),
                            stack.push(restore_mark(c, v.s.len() as int, false, true)).push(closed_mark(c, t)),
                        )
                    } else {
                        ScsNext::Stuck
                    },
                    _ => ScsNext::Stuck,
                }
            } else {
                ScsNext::Stuck
            }
        },
        _ => ScsNext::Stuck,
    }
}

/// The fuel [`scs_step`] takes to go on from `c` (VS-scs): three for a
/// `LookStart`, whose open frame (two steps' worth, as
/// `spec_napl::napl_cost`) and restore frame (a frame's memory more)
/// `assert::scs::scs_started` accounts for; two for a `LookEnd`, whose
/// restore frame and closed frame (a match call) `assert::scs::scs_ended`
/// accounts for.
pub(crate) open spec fn scs_cost<U>(prog: Program<U>, c: Config) -> nat {
    if prog.insts@[c.pc] is LookStart {
        3
    } else {
        2
    }
}

/// `spec::vm_run_cv`'s scan_substring arm from `c` with `fuel` (VS-scs),
/// where `spec::group_step`, `spec::cond_step` and `spec_napl::napl_step`
/// are `Stuck`: [`scs_step`]'s, for [`scs_cost`]'s fuel, over the view it
/// leaves in force. The same expression as the arm, so that a lemma that
/// states `vm_run_cv`'s step at a group's instruction can name it.
pub(crate) open spec fn scs_run_cv<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
) -> Option<super::spec::Ended> {
    if fuel >= scs_cost(prog, c) {
        match scs_step(prog, v, c, stack) {
            ScsNext::Go(w, n, st) => super::spec::vm_run_cv(prog, w, n, st, (fuel - scs_cost(prog, c)) as nat),
            ScsNext::Back(st) => super::spec::vm_back_cv(prog, v, st, (fuel - scs_cost(prog, c)) as nat),
            ScsNext::Stuck => None,
        }
    } else {
        None
    }
}

/// `spec::vm_run_cs`'s scan_substring arm from `c` with `fuel` (BT-scs),
/// where no variable-length lookbehind steps: [`scs_run_cv`]'s, in the
/// run native code answers as. The same expression as the arm, so that a
/// lemma stating `vm_run_cs`'s step can name it.
pub(crate) open spec fn scs_run_cs<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
) -> Option<super::spec::Ended> {
    if fuel >= scs_cost(prog, c) {
        match scs_step(prog, v, c, stack) {
            ScsNext::Go(w, n, st) => super::spec::vm_run_cs(prog, ctx, w, n, st, (fuel - scs_cost(prog, c)) as nat),
            ScsNext::Back(st) => super::spec::vm_back_cs(prog, ctx, v, st, (fuel - scs_cost(prog, c)) as nat),
            ScsNext::Stuck => None,
        }
    } else {
        None
    }
}

/// `spec_csm::vm_run_csm`'s scan_substring arm (BT-scs), where no
/// variable-length lookbehind steps: [`scs_run_cs`]'s with the last mark.
/// `f` is one less than the fuel the arm has, so that the run's measure
/// decreases into it; every [`scs_cost`] is at least one. Opaque, so that
/// the run's unfoldings at other instructions do not weigh it.
#[verifier::opaque]
pub(crate) open spec fn scs_run_csm<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    stack: Seq<ChoiceC>,
    f: nat,
) -> Option<(super::spec::Ended, super::spec::MarkPair)>
    decreases f, 3nat,
{
    if f + 1 >= scs_cost(prog, c) {
        match scs_step(prog, v, c, stack) {
            ScsNext::Go(w, n, st) => super::spec_csm::vm_run_csm(prog, ctx, w, last, n, st, (f + 1 - scs_cost(prog, c)) as nat),
            ScsNext::Back(st) => super::spec_csm::vm_back_csm(prog, ctx, v, last, st, (f + 1 - scs_cost(prog, c)) as nat),
            ScsNext::Stuck => None,
        }
    } else {
        None
    }
}

/// Where [`scs_step`] is `Stuck`, [`scs_run_csm`] is `None`.
pub(crate) proof fn lemma_scs_run_csm_stuck<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    stack: Seq<ChoiceC>,
)
    requires
        scs_step(prog, v, c, stack) is Stuck,
    ensures
        forall|f: nat| #[trigger] scs_run_csm(prog, ctx, v, last, c, stack, f) is None,
{
    assert forall|f: nat| #[trigger] scs_run_csm(prog, ctx, v, last, c, stack, f) is None by {
        reveal_with_fuel(scs_run_csm, 1);
    }
}

/// The view backtracking onto `ch` leaves in force in `spec::vm_run_cs`
/// (BT-scs): [`back_view`] in a program with a [`scs_at`] lookaround, the
/// view in force in one with none (whose runs push no restore marker), so
/// that `spec::vm_run_cs` stays `spec::vm_run_c` over any stack of such a
/// program (`spec::lemma_back_cs_c`). Opaque; [`lemma_cs_view`] reads it.
#[verifier::opaque]
pub(crate) open spec fn cs_view<U>(prog: Program<U>, v: AttemptView<U>, ch: ChoiceC) -> AttemptView<U> {
    if no_scs(prog) {
        v
    } else {
        back_view(v, ch)
    }
}

/// What [`cs_view`] is: the view in force for a choice point that is no
/// restore marker or in a program with no [`scs_at`] lookaround, else
/// [`back_view`]'s.
pub(crate) proof fn lemma_cs_view<U>(prog: Program<U>, v: AttemptView<U>, ch: ChoiceC)
    ensures
        !is_restore(ch) || no_scs(prog) ==> cs_view(prog, v, ch) == v,
        !no_scs(prog) ==> cs_view(prog, v, ch) == back_view(v, ch),
{
    reveal(cs_view);
    reveal(back_view);
}

/// A program with no non-atomic positive lookaround (`spec_napl::no_na`)
/// has no [`scs_at`] one.
pub(crate) proof fn lemma_no_na_no_scs<U>(prog: Program<U>)
    requires
        super::spec_napl::no_na(prog),
    ensures
        no_scs(prog),
{
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !#[trigger] scs_at(prog, k) by {
        assert(!super::spec_napl::na_inst(prog.insts@[k]));
    }
}

/// A program with no non-atomic positive lookaround (`spec_napl::no_na`)
/// has no [`scs_at`] one, so takes no [`scs_step`] (BT-scs: the runs
/// `spec::vm_run_cs` is related to `spec::vm_run_c` over).
pub(crate) proof fn lemma_no_na_scs<U>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>)
    requires
        super::spec_napl::no_na(prog),
        0 <= c.pc < prog.insts@.len(),
    ensures
        no_scs(prog),
        scs_step(prog, v, c, stack) is Stuck,
{
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !#[trigger] scs_at(prog, k) by {
        assert(!super::spec_napl::na_inst(prog.insts@[k]));
    }
    lemma_scs_stuck(prog, v, c, stack);
}

/// Where [`scs_step`] is `Stuck`, [`scs_run_cv`] is `None`.
pub(crate) proof fn lemma_scs_run_stuck<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        scs_step(prog, v, c, stack) is Stuck,
    ensures
        scs_run_cv(prog, v, c, stack, fuel) is None,
{
}

/// A program with no [`scs_at`] lookaround takes no [`scs_step`]: it is
/// `Stuck` at every state.
pub(crate) proof fn lemma_scs_stuck<U>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>)
    requires
        no_scs(prog),
        0 <= c.pc < prog.insts@.len(),
    ensures
        scs_step(prog, v, c, stack) is Stuck,
{
    reveal(scs_step);
    if prog.insts@[c.pc] is LookEnd {
        let t = top_open(stack, true);
        if 0 <= t && t + 1 < stack.len() {
            if let ChoiceC::Mark(m, _) = stack[t] {
                if scs_at(prog, m.pc) {
                    assert(!scs_at(prog, m.pc));
                }
            }
        }
    }
}

/// At an instruction that is neither a [`scs_at`] lookaround's `LookStart`
/// nor a `LookEnd`, [`scs_step`] is `Stuck`.
pub(crate) proof fn lemma_scs_other<U>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>)
    requires
        0 <= c.pc < prog.insts@.len(),
        !scs_at(prog, c.pc),
        !(prog.insts@[c.pc] is LookEnd),
    ensures
        scs_step(prog, v, c, stack) is Stuck,
{
    reveal(scs_step);
}

/// [`scs_step`] at a [`scs_at`] lookaround's `LookStart`, unfolded.
pub(crate) proof fn lemma_scs_look_start<U>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>)
    requires
        scs_at(prog, c.pc),
    ensures
        scs_span_at(prog, c) == Some(None::<(int, int)>) ==> scs_step(prog, v, c, stack) == ScsNext::<U>::Back(stack),
        scs_span_at(prog, c) matches Some(Some((from, to))) ==> scs_step(prog, v, c, stack) == if v.floor <= from <= to
            <= v.end && to <= v.whole.len() {
            ScsNext::Go(
                cut_scs(v, to),
                moved(c, c.pc + 1, from),
                stack.push(ChoiceC::Mark(c, MarkKind::Look)).push(restore_mark(c, v.s.len() as int, v.noteol, v.in_scs)),
            )
        } else {
            ScsNext::Stuck
        },
        scs_span_at(prog, c) is None ==> scs_step(prog, v, c, stack) is Stuck,
{
    reveal(scs_step);
}

/// [`scs_step`] at a `LookEnd` that ends the [`scs_at`] lookaround whose
/// mark `spec_napl::top_open` finds (at `t`), with its restore marker
/// just above (at `t + 1`), unfolded.
pub(crate) proof fn lemma_scs_look_end<U>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, t: int)
    requires
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] is LookEnd,
        t == top_open(stack, true),
        0 <= t && t + 1 < stack.len(),
        is_restore(stack[t + 1]),
        stack[t] is Mark,
        scs_at(prog, snap(stack[t]).pc),
        prog.insts@[snap(stack[t]).pc]->end as int == c.pc,
    ensures
        scs_step(prog, v, c, stack) == ScsNext::Go(
            AttemptView { noteol: false, ..back_view(v, stack[t + 1]) },
            moved(c, c.pc + 1, snap(stack[t]).pos),
            stack.push(restore_mark(c, v.s.len() as int, false, true)).push(closed_mark(c, t)),
        ),
{
    reveal(scs_step);
}

/// #153 (VS-scs): the view a scan_substring's `LookEnd` goes on over has
/// `NOTEOL` off, whatever the view its `LookStart` left had; only
/// backtracking onto that restore marker, still on the stack below the
/// body's choice points, puts it back.
pub(crate) proof fn lemma_scs_noteol_kept<U>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>)
    requires
        scs_step(prog, v, c, stack) matches ScsNext::Go(_, _, _),
        prog.insts@[c.pc] is LookEnd,
    ensures
        scs_step(prog, v, c, stack) matches ScsNext::Go(w, _, st) && !w.noteol && st.len() == stack.len() + 2
            && st.subrange(0, stack.len() as int) == stack,
{
    reveal(scs_step);
    let t = top_open(stack, true);
    let st = stack.push(restore_mark(c, v.s.len() as int, false, true)).push(closed_mark(c, t));
    assert(st.subrange(0, stack.len() as int) =~= stack);
}

// ---- The run's arm ----

/// At a [`scs_at`] lookaround's `LookStart`, `spec::vm_run_cv` takes
/// [`scs_step`] for three steps' fuel ([`scs_cost`]): the group, condition
/// and non-atomic lookaround steps take none of it.
pub(crate) proof fn lemma_run_cv_scs_start<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, k: nat)
    requires
        scs_at(prog, c.pc),
    ensures
        super::spec::vm_run_cv(prog, v, c, stack, k + 3) == match scs_step(prog, v, c, stack) {
            ScsNext::Go(w, n, st) => super::spec::vm_run_cv(prog, w, n, st, k),
            ScsNext::Back(st) => super::spec::vm_back_cv(prog, v, st, k),
            ScsNext::Stuck => None,
        },
{
    lemma_scs_apart(prog, c.pc);
    // VS-vlb: no variable-length lookbehind steps here (a scan_substring is
    // no atomic lookaround).
    reveal(super::spec_vlb::vlb_step);
    assert(!super::spec_vlb::look_v_at(prog, c.pc));
    assert(super::spec_vlb::vlb_step(prog, v, c, stack) is Stuck);
    reveal(super::spec_napl::napl_step);
    assert(super::spec::group_step(prog, v, c, stack) is Stuck);
    assert(super::spec::cond_step(prog, v, c, stack) is Stuck);
    assert(super::spec_napl::napl_step(prog, v, c, stack) is Stuck);
    super::spec_napl::lemma_run_cv_napl(prog, v, c, stack, k + 1);
    assert(super::spec_napl::napl_cost(prog, c) == 2);
    assert(scs_cost(prog, c) == 3);
}

/// At a `LookEnd` of a [`scs_prog`] program, `spec::vm_run_cv` takes
/// [`scs_step`] for two steps' fuel ([`scs_cost`]): with no condition or
/// non-atomic lookaround in the program, and the `LookEnd` no group
/// lookaround's ([`g_end`]), the other group steps take none of it.
pub(crate) proof fn lemma_run_cv_scs_end<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, k: nat)
    requires
        scs_prog(prog),
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] is LookEnd,
        !g_end(prog, c.pc),
    ensures
        super::spec::vm_run_cv(prog, v, c, stack, k + 2) == match scs_step(prog, v, c, stack) {
            ScsNext::Go(w, n, st) => super::spec::vm_run_cv(prog, w, n, st, k),
            ScsNext::Back(st) => super::spec::vm_back_cv(prog, v, st, k),
            ScsNext::Stuck => None,
        },
{
    lemma_scs_prog(prog);
    // VS-vlb: `no_napl` leaves no variable-length lookbehind.
    super::spec_vlb::lemma_no_napl_vlb(prog, v, c, stack);
    reveal(super::spec_napl::napl_step);
    let i = super::spec::top_mark(stack, true);
    let t = top_open(stack, true);
    super::spec::lemma_top_mark(stack, true);
    super::spec_napl::lemma_top_open(stack, true);
    if 0 <= i < stack.len() {
        if let ChoiceC::Mark(m, _) = stack[i] {
            assert(!(look_g_at(prog, m.pc) && prog.insts@[m.pc]->end as int == c.pc));
            assert(!super::spec::look_c_at(prog, m.pc));
        }
    }
    if 0 <= t < stack.len() {
        if let ChoiceC::Mark(m, _) = stack[t] {
            assert(!(look_g_at(prog, m.pc) && prog.insts@[m.pc]->end as int == c.pc));
            assert(!look_n_at(prog, m.pc));
        }
    }
    assert(super::spec::group_step(prog, v, c, stack) is Stuck);
    assert(super::spec::cond_step(prog, v, c, stack) is Stuck);
    assert(super::spec_napl::napl_step(prog, v, c, stack) is Stuck);
    assert(!look1_at(prog, c.pc));
    super::spec_napl::lemma_run_cv_napl(prog, v, c, stack, k + 1);
    assert(super::spec_napl::napl_cost(prog, c) == 1);
    assert(scs_cost(prog, c) == 2);
}

/// At a [`scs_at`] lookaround's `LookStart` or a `LookEnd` of a
/// [`scs_prog`] program, `spec::vm_run_cs` (the run native code answers
/// as, BT-scs) takes [`scs_run_cs`]: the group, condition, non-atomic and
/// variable-length lookbehind steps take none of the fuel.
pub(crate) proof fn lemma_run_cs_scs<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        scs_prog(prog),
        0 <= c.pc < prog.insts@.len(),
        scs_at(prog, c.pc) || prog.insts@[c.pc] is LookEnd && !g_end(prog, c.pc),
        fuel >= scs_cost(prog, c),
    ensures
        super::spec::vm_run_cs(prog, ctx, v, c, stack, fuel) == scs_run_cs(prog, ctx, v, c, stack, fuel),
{
    lemma_scs_prog(prog);
    super::spec_vlb::lemma_no_napl_vlb(prog, v, c, stack);
    reveal(super::spec_napl::napl_step);
    if scs_at(prog, c.pc) {
        lemma_scs_apart(prog, c.pc);
    } else {
        let i = super::spec::top_mark(stack, true);
        let t = top_open(stack, true);
        super::spec::lemma_top_mark(stack, true);
        super::spec_napl::lemma_top_open(stack, true);
        if 0 <= i < stack.len() {
            if let ChoiceC::Mark(m, _) = stack[i] {
                assert(!(look_g_at(prog, m.pc) && prog.insts@[m.pc]->end as int == c.pc));
                assert(!super::spec::look_c_at(prog, m.pc));
            }
        }
        if 0 <= t < stack.len() {
            if let ChoiceC::Mark(m, _) = stack[t] {
                assert(!(look_g_at(prog, m.pc) && prog.insts@[m.pc]->end as int == c.pc));
                assert(!look_n_at(prog, m.pc));
            }
        }
    }
    assert(super::spec::group_step(prog, v, c, stack) is Stuck);
    assert(super::spec::cond_step(prog, v, c, stack) is Stuck);
    assert(super::spec_napl::napl_step(prog, v, c, stack) is Stuck);
    assert(!look1_at(prog, c.pc));
    assert(super::spec::rv_verbs(prog));
    assert(super::spec_napl::napl_cost(prog, c) <= scs_cost(prog, c));
    super::spec_napl::lemma_run_cs_napl(prog, ctx, v, c, stack, (fuel - super::spec_napl::napl_cost(prog, c)) as nat);
}

/// [`lemma_run_cs_scs`] for `spec_csm::vm_run_csm` (BT-scs, the run the
/// native relation stands for): at a [`scs_at`] lookaround's `LookStart`
/// or a `LookEnd` of a [`scs_prog`] program with no mark-setting verb,
/// [`scs_step`]'s step for [`scs_cost`]'s fuel, with the last mark kept.
pub(crate) proof fn lemma_run_csm_scs<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    last: int,
    c: Config,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        scs_prog(prog),
        super::spec::no_mark(prog),
        0 <= c.pc < prog.insts@.len(),
        scs_at(prog, c.pc) || prog.insts@[c.pc] is LookEnd && !g_end(prog, c.pc),
        fuel >= scs_cost(prog, c),
    ensures
        super::spec_csm::vm_run_csm(prog, ctx, v, last, c, stack, fuel) == match scs_step(prog, v, c, stack) {
            ScsNext::Go(w, n, st) => super::spec_csm::vm_run_csm(prog, ctx, w, last, n, st, (fuel - scs_cost(prog, c)) as nat),
            ScsNext::Back(st) => super::spec_csm::vm_back_csm(prog, ctx, v, last, st, (fuel - scs_cost(prog, c)) as nat),
            ScsNext::Stuck => None,
        },
{
    lemma_scs_prog(prog);
    super::spec_vlb::lemma_no_napl_vlb(prog, v, c, stack);
    reveal(super::spec_napl::napl_step);
    if scs_at(prog, c.pc) {
        lemma_scs_apart(prog, c.pc);
    } else {
        let i = super::spec::top_mark(stack, true);
        let t = top_open(stack, true);
        super::spec::lemma_top_mark(stack, true);
        super::spec_napl::lemma_top_open(stack, true);
        if 0 <= i < stack.len() {
            if let ChoiceC::Mark(m, _) = stack[i] {
                assert(!(look_g_at(prog, m.pc) && prog.insts@[m.pc]->end as int == c.pc));
                assert(!super::spec::look_c_at(prog, m.pc));
            }
        }
        if 0 <= t < stack.len() {
            if let ChoiceC::Mark(m, _) = stack[t] {
                assert(!(look_g_at(prog, m.pc) && prog.insts@[m.pc]->end as int == c.pc));
                assert(!look_n_at(prog, m.pc));
            }
        }
    }
    assert(super::spec::group_step(prog, v, c, stack) is Stuck);
    assert(super::spec::cond_step(prog, v, c, stack) is Stuck);
    assert(super::spec_napl::napl_step(prog, v, c, stack) is Stuck);
    assert(!look1_at(prog, c.pc));
    assert(super::spec::rv_verbs(prog));
    assert(super::spec_csm::csm_nv(prog));
    assert(super::spec_napl::napl_cost(prog, c) <= scs_cost(prog, c));
    let k = (fuel - super::spec_napl::napl_cost(prog, c)) as nat;
    super::spec_csm::lemma_run_csm_napl(prog, ctx, v, last, c, stack, k);
    assert(k + super::spec_napl::napl_cost(prog, c) == fuel);
    reveal_with_fuel(scs_run_csm, 1);
}

/// Backtracking onto a restore marker in `spec::vm_run_cs` (BT-scs, the
/// restore site's resume): popped, a step, and on down the stack over the
/// view it puts back, in a program with a [`scs_at`] lookaround.
pub(crate) proof fn lemma_back_cs_restore<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    st: Seq<ChoiceC>,
    c: Config,
    len: int,
    noteol: bool,
    in_scs: bool,
    fuel: nat,
)
    requires
        !no_scs(prog),
    ensures
        super::spec::vm_back_cs(prog, ctx, v, st.push(restore_mark(c, len, noteol, in_scs)), fuel) == if fuel == 0 {
            None
        } else {
            super::spec::vm_back_cs(
                prog,
                ctx,
                AttemptView {
                    s: v.whole.subrange(0, len),
                    noteol,
                    in_scs,
                    true_end: if in_scs {
                        len
                    } else {
                        v.whole.len() as int
                    },
                    ..v
                },
                st,
                (fuel - 1) as nat,
            )
        },
{
    let s2 = st.push(restore_mark(c, len, noteol, in_scs));
    super::spec::lemma_back_cs_unfold(prog, ctx, v, s2, fuel);
    assert(s2.drop_last() =~= st);
    lemma_back_restore(v, c, len, noteol, in_scs);
    lemma_cs_view(prog, v, s2.last());
    assert(!super::spec::look_c_at(prog, rs_pc(noteol, in_scs)));
}

/// The view a restore marker of the whole subject's length puts back is
/// the whole subject (BT-scs: a frame pop leaving a scanned body at the top
/// level is a step from a prefix view's `btnative::rel_core` back to
/// `btnative::rel_whole`, whose `v.whole == v.s` this gives).
pub(crate) proof fn lemma_back_whole<U>(v: AttemptView<U>, c: Config, noteol: bool, in_scs: bool)
    ensures
        back_view(v, restore_mark(c, v.whole.len() as int, noteol, in_scs)).s == v.whole,
        back_view(v, restore_mark(c, v.whole.len() as int, noteol, in_scs)).whole == v.whole,
        back_view(v, restore_mark(c, v.whole.len() as int, noteol, in_scs)).true_end == v.whole.len(),
{
    lemma_back_restore(v, c, v.whole.len() as int, noteol, in_scs);
    assert(v.whole.subrange(0, v.whole.len() as int) =~= v.whole);
}

/// With less fuel than [`scs_cost`], `spec::vm_run_cv` ends nowhere at a
/// [`scs_at`] lookaround's `LookStart` or at a `LookEnd` of a [`scs_prog`]
/// program (VS-scs).
pub(crate) proof fn lemma_run_cv_scs_short<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        scs_prog(prog),
        scs_at(prog, c.pc) && fuel < 3 || 0 <= c.pc < prog.insts@.len() && prog.insts@[c.pc] is LookEnd && !g_end(prog, c.pc) && fuel < 2,
    ensures
        super::spec::vm_run_cv(prog, v, c, stack, fuel) is None,
{
    lemma_scs_prog(prog);
    // VS-vlb: `no_napl` leaves no variable-length lookbehind.
    super::spec_vlb::lemma_no_napl_vlb(prog, v, c, stack);
    reveal(super::spec_napl::napl_step);
    if scs_at(prog, c.pc) {
        lemma_scs_apart(prog, c.pc);
    }
    let i = super::spec::top_mark(stack, true);
    let t = top_open(stack, true);
    super::spec::lemma_top_mark(stack, true);
    super::spec_napl::lemma_top_open(stack, true);
    if 0 <= i < stack.len() {
        if let ChoiceC::Mark(m, _) = stack[i] {
            assert(!(look_g_at(prog, m.pc) && prog.insts@[m.pc]->end as int == c.pc));
            assert(!super::spec::look_c_at(prog, m.pc));
        }
    }
    if 0 <= t < stack.len() {
        if let ChoiceC::Mark(m, _) = stack[t] {
            assert(!(look_g_at(prog, m.pc) && prog.insts@[m.pc]->end as int == c.pc));
            assert(!look_n_at(prog, m.pc));
        }
    }
    assert(super::spec::group_step(prog, v, c, stack) is Stuck);
    assert(super::spec::cond_step(prog, v, c, stack) is Stuck);
    assert(super::spec_napl::napl_step(prog, v, c, stack) is Stuck);
    assert(!look1_at(prog, c.pc));
    if fuel >= super::spec_napl::napl_cost(prog, c) {
        super::spec_napl::lemma_run_cv_napl(prog, v, c, stack, (fuel - super::spec_napl::napl_cost(prog, c)) as nat);
    } else {
        reveal_with_fuel(super::spec::vm_run_cv, 1);
        assert(super::spec::verb_kind(prog, c.pc) is None);
        assert(!super::spec::accept_at(prog, c.pc));
        assert(!super::spec::local_item(prog.insts@[c.pc]));
        assert(!super::spec::state_inst(prog.insts@[c.pc]));
    }
}

// ---- The runs with no scan_substring arm ----

/// A step's stack from a [`no_rs`] stack at an instruction of the program
/// is [`no_rs`]: `spec::group_step`, `spec::cond_step`,
/// `spec::accept_step` and `spec_napl::napl_step` push only marks at an
/// instruction of the program or a closed marker (-1), or cut the stack.
/// What `spec::lemma_run_cs_nv` and its companions carry over the runs
/// with no scan_substring arm (`spec::vm_run_cs`), whose stacks then hold
/// no restore marker, so that a mark's pop reads the view as both runs do
/// ([`lemma_back_view`]).
pub(crate) proof fn lemma_steps_no_rs<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>)
    requires
        no_rs(stack),
        0 <= c.pc < prog.insts@.len(),
    ensures
        super::spec::group_step(prog, v, c, stack) matches super::spec::GroupNext::Go(_, st) ==> no_rs(st),
        super::spec::group_step(prog, v, c, stack) matches super::spec::GroupNext::Back(st) ==> no_rs(st),
        super::spec::cond_step(prog, v, c, stack) matches super::spec::GroupNext::Go(_, st) ==> no_rs(st),
        super::spec::cond_step(prog, v, c, stack) matches super::spec::GroupNext::Back(st) ==> no_rs(st),
        super::spec::accept_step(prog, v, c, stack) matches super::spec::GroupNext::Go(_, st) ==> no_rs(st),
        super::spec::accept_step(prog, v, c, stack) matches super::spec::GroupNext::Back(st) ==> no_rs(st),
        super::spec_napl::napl_step(prog, v, c, stack) matches super::spec::GroupNext::Go(_, st) ==> no_rs(st),
        super::spec_napl::napl_step(prog, v, c, stack) matches super::spec::GroupNext::Back(st) ==> no_rs(st),
{
    lemma_no_rs(stack);
    reveal(super::spec_napl::napl_step);
    if let Inst::LookStart { look, end, .. } = prog.insts@[c.pc] {
        if let LookKind::Behind { max, .. } = look.kind {
            // VS-lbu-c: a UTF lookbehind's walk back pushes its mark or
            // keeps the stack (#1826).
            super::spec_lbu::lemma_behind_u_places(prog, v, c, stack, max, look.negated, end as int);
        }
    }
    assert(!is_restore(ChoiceC::Mark(c, MarkKind::Look)));
    assert(!is_restore(ChoiceC::Mark(c, MarkKind::Atomic)));
    assert(no_rs(stack.push(ChoiceC::Mark(c, MarkKind::Look))));
    assert(no_rs(stack.push(ChoiceC::Mark(c, MarkKind::Atomic))));
    let tf = super::spec::top_mark(stack, false);
    let tt = super::spec::top_mark(stack, true);
    super::spec::lemma_top_mark(stack, false);
    if 0 <= tf < stack.len() {
        assert(no_rs(stack.subrange(0, tf)));
    }
    if 0 <= tt < stack.len() {
        assert(no_rs(stack.subrange(0, tt)));
    }
    assert(!is_restore(closed_mark(c, top_open(stack, false))));
    assert(!is_restore(closed_mark(c, top_open(stack, true))));
}

/// A run's push of a choice point at an instruction of the program keeps
/// [`no_rs`]: `ChoiceC::At`, `ChoiceC::Rep`, `ChoiceC::Verb` and
/// `ChoiceC::Rec` are no marks.
pub(crate) proof fn lemma_push_no_rs(stack: Seq<ChoiceC>, ch: ChoiceC)
    requires
        no_rs(stack),
        !(ch is Mark) || !restore_pc(snap(ch).pc),
    ensures
        no_rs(stack.push(ch)),
{
    lemma_no_rs(stack);
}

/// The machine's stack `s` holds no scan-substring restore frame (a look
/// frame with `assert::scs_frame`'s `aux`, from `assert::SCS` up): what the
/// verbs' unwinding (`verbs::unwind`) asks, so that dropping frames keeps
/// the view, as the state model's cut does; their frames (`verbs::verb_frames`)
/// give it.
/// VS-vlb part 2: nor a variable-length lookbehind's retry frame (`aux` 6
/// and up, `spec_vlb::retry_frame`), which backtracking would resume.
pub(crate) open spec fn no_rs_frames(s: Seq<Frame>) -> bool {
    forall|i: int|
        0 <= i < s.len() ==> !(#[trigger] s[i] matches Frame::Group { kind, aux, .. } && kind == GroupKind::Look
            && super::assert::SCS <= aux)
}

/// The marks of a program that is no [`scs_prog`] one (`spec::marks_ok`)
/// are no restore markers: `spec::mark_ok` admits one only in such a
/// program ([`scs_mark`]).
pub(crate) proof fn lemma_marks_ok_no_rs<U>(prog: Program<U>, stack: Seq<ChoiceC>)
    requires
        super::spec::marks_ok(prog, stack),
        !scs_prog(prog),
    ensures
        no_rs(stack),
{
    assert forall|i: int| 0 <= i < stack.len() implies !#[trigger] is_restore(stack[i]) by {
        assert(super::spec::mark_ok(prog, stack[i]));
    }
}

/// A stack of the verbs' contexts (`spec::stack_ctx`) holds no restore
/// marker: its marks are atomic groups' or `spec::look_gc_at`
/// lookarounds', each at an instruction of the program.
pub(crate) proof fn lemma_ctx_no_rs<U>(prog: Program<U>, ctx: Seq<int>, stack: Seq<ChoiceC>)
    requires
        super::spec::stack_ctx(prog, ctx, stack),
    ensures
        no_rs(stack),
{
    super::spec::lemma_stack_ctx_at(prog, ctx, stack, -1);
    assert forall|i: int| 0 <= i < stack.len() implies !#[trigger] is_restore(stack[i]) by {
        assert(super::spec::mark_ok(prog, stack[i]));
        assert(super::spec_napl::mark_gc(prog, stack[i]));
    }
}

// ---- An example ----

/// The step on a small program (VS-scs): `Save 2; Save 3; LookStart scs(0);
/// Jump; LookEnd; Match` with list 0 = `[1]`, from a state whose group 1 is
/// set to `(0, 1)`: the `LookStart` pushes its mark and the restore marker
/// of the view and goes on at 0 over the subject cut at 1 with `NOTEOL`
/// off; the `LookEnd` then pushes the inner restore marker and the closed
/// marker, and goes on at the mark's position over the outer subject with
/// `NOTEOL` off (#153); backtracking onto the outer restore marker puts
/// `NOTEOL` back.
pub(crate) proof fn lemma_scs_example<U>(prog: Program<U>, v: AttemptView<U>, c: Config)
    requires
        prog.insts@.len() == 6,
        prog.insts@[2] matches Inst::LookStart { look, end, cond_no } && cond_no is None && !look.atomic
            && !look.negated && end == 4 && look.kind == (LookKind::ScanSubstring { list: 0 }),
        prog.insts@[3] is Jump,
        prog.insts@[4] is LookEnd,
        prog.lists@.len() == 1,
        prog.lists@[0]@ == seq![1u32],
        c.pc == 2,
        c.slots.len() == 4,
        c.slots[2] == Some(0int),
        c.slots[3] == Some(1int),
        v.floor == 0,
        v.whole.len() == 3,
        v.s == v.whole,
        v.noteol,
        !v.in_scs,
        v.end == 3,
        c.pos == 2,
    ensures
        ({
            let stack = Seq::<ChoiceC>::empty();
            let s1 = stack.push(ChoiceC::Mark(c, MarkKind::Look)).push(restore_mark(c, 3, true, false));
            let c1 = moved(c, 3, 0);
            let w = cut_scs(v, 1);
            &&& scs_step(prog, v, c, stack) == ScsNext::Go(w, c1, s1)
            &&& !w.noteol && w.s.len() == 1
            &&& back_view(w, s1[1]).noteol && back_view(w, s1[1]).s.len() == 3 && !back_view(w, s1[1]).in_scs
            &&& top_open(s1, true) == 0
            &&& scs_step(prog, w, moved(c1, 4, 0), s1) == ScsNext::Go(
                AttemptView { s: v.whole.subrange(0, 3), noteol: false, in_scs: false, true_end: 3, ..w },
                moved(moved(c1, 4, 0), 5, 2),
                s1.push(restore_mark(moved(c1, 4, 0), 1, false, true)).push(closed_mark(moved(c1, 4, 0), 0)),
            )
        }),
{
    reveal(scs_step);
    let stack = Seq::<ChoiceC>::empty();
    assert(scs_at(prog, 2));
    assert(scs_list(prog, 2) == 0);
    assert(ref_in(c.slots, 1));
    assert(ref_span_c(c.slots, 1) == Some((0int, 1int)));
    assert(scs_span(c.slots, prog.lists@[0]@, 0) == Some(Some((0int, 1int))));
    assert(scs_span_at(prog, c) == Some(Some((0int, 1int))));
    let s1 = stack.push(ChoiceC::Mark(c, MarkKind::Look)).push(restore_mark(c, 3, true, false));
    assert(s1[1] == restore_mark(c, 3, true, false));
    lemma_back_restore(cut_scs(v, 1), c, 3, true, false);
    // The `LookEnd`'s search passes over the restore marker, a
    // lookaround's mark at no instruction, to the mark below it.
    assert(s1.last() == s1[1]);
    assert(s1.drop_last().last() == s1[0]);
    reveal_with_fuel(top_open, 3);
    assert(top_open(s1, true) == 0);
}

// ---- A backreference past the view (the witness over a scanned group) ----

/// A caseless walk from past the window `s` (VS-scs): it reads no
/// character there, so it ends where it started or fails.
pub(crate) proof fn lemma_refu_walk_past<U: CodeUnit>(
    utf: bool,
    whole: Seq<U>,
    s: Seq<U>,
    p: int,
    end: int,
    e: int,
    opts: super::unicode::CaseOpts,
)
    requires
        e > s.len(),
    ensures
        super::spec::refu_walk(utf, whole, s, p, end, e, opts) matches Some(x) ==> x == e,
{
    reveal(super::spec::refu_walk);
    super::spec::lemma_char_len(s, utf, e);
}

/// A backreference's step from past the view (VS-scs): no compare holds
/// there, so it goes on only where it stands (an unset group's, with
/// `MATCH_UNSET_BACKREF`, or an empty caseless walk), or fails. The
/// witness bound over a scanned group's view is the subject's, so a
/// configuration it justifies may stand past the view.
pub(crate) proof fn lemma_ref_next_past<U: CodeUnit>(prog: Program<U>, v: super::spec::AttemptView<U>, c: super::spec::Config, inst: Inst)
    requires
        c.pos > v.s.len(),
    ensures
        super::spec::ref_next_c(prog, v, c, inst) matches Some(Some(e)) ==> e == c.pos,
{
    reveal(super::spec::literal_spec);
    reveal(super::spec::literal_i_spec);
    let opts = super::unicode::CaseOpts::spec_from_extra(prog.extra_options);
    let g = match inst {
        Inst::Backref { group, .. } => Some(group as int),
        Inst::BackrefList { list, .. } => if list < prog.lists@.len() {
            super::spec::ref_first_c(c.slots, prog.lists@[list as int]@, 0)
        } else {
            None
        },
        _ => None,
    };
    if let Some(g) = g {
        if let Some((b, e)) = super::spec::ref_span_c(c.slots, g) {
            lemma_refu_walk_past(prog.utf, v.whole, v.s, b, e, c.pos, opts);
        }
    }
    // BT-refu-wide: the wide view's backreference walks as in UTF mode.
    if let Inst::BackrefWide { group, extra, .. } = inst {
        if let Some((b, e)) = super::spec::ref_span_c(c.slots, group as int) {
            lemma_refu_walk_past(true, v.whole, v.s, b, e, c.pos, super::unicode::CaseOpts::spec_from_extra(extra));
        }
    }
    // VS-refc: under its own case options.
    if let Inst::BackrefCaseless { group, extra } = inst {
        if let Some((b, e)) = super::spec::ref_span_c(c.slots, group as int) {
            lemma_refu_walk_past(prog.utf, v.whole, v.s, b, e, c.pos, super::unicode::CaseOpts::spec_from_extra(extra));
        }
    }
}

} // verus!
