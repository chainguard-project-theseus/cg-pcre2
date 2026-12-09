//! Variable-length lookbehinds in the state model (VS-vlb, lane H; proof
//! and spec only): outside UTF mode, an atomic `(?<=...)` or `(?<!...)`
//! whose body matches `min..=max` characters with `min < max`
//! ([`look_v_at`]).
//!
//! The VM tries the longest length first (`assert::look_behind`): it walks
//! back `chars = min(max, pos - floor)` characters, pushes the open frame
//! and, with a shorter length left, a retry frame right above it
//! (`aux` `RETRY + left`, `left = chars - min`), and runs the body from
//! there. A body that ends anywhere but where the assertion started fails
//! at the `LookEnd`, with no cut, charging a match call for each frame its
//! search for the open frame walked (`assert::look_end`). Backtracking onto
//! the retry frame tries the next shorter length, one character later
//! (`assert::retry`), with a retry frame of its own while one is left.
//!
//! The state model keeps one choice point per pending length, as the VM
//! keeps one retry frame: a `ChoiceC::Rep` whose configuration is at the
//! lookbehind's `LookStart` ([`is_retry`]), with the try's start as its
//! position and the lengths left as its count. No `RepeatOne` is at a
//! `LookStart`, so no existing reading of a repeat's choice point meets
//! one, and `spec::top_mark` passes over it as `assert::find_open` skips a
//! retry frame.
//!
//! - [`vlb_step`] runs the `LookStart` (the mark, then the retry choice
//!   point, then the body at the longest length's start) and the
//!   `LookEnd` (a failure with the stack kept where the body ended
//!   elsewhere, else the lookaround's end as `spec::group_step` ends a
//!   `spec::look_g_at` one), for [`vlb_cost`]'s fuel.
//! - [`retry_step`] runs backtracking onto a retry choice point.
//!
//! Native code takes an atomic one with no condition (`vm::bt::bt_scan`'s
//! vlb arm, `linear::native::btvlb`; BT-vlb, JIT-LOOK-vlb-bt.md); in UTF
//! mode with the bail class's guard, in a program with no verb of any
//! kind and no recursion (`vm::bt::utf_looks`; BT-vlb-u, #2005). A
//! condition over one stays on the VM.

#[cfg(verus_keep_ghost)]
use super::prog::{Inst, LookKind, Program};
#[cfg(verus_keep_ghost)]
use super::spec::{
    AttemptView, ChoiceC, Config, GroupNext, MarkKind, look_g_at, look1_at, mark_neg, moved, snap,
    snap_of, top_mark,
};
#[cfg(verus_keep_ghost)]
use super::stack::{Frame, GroupKind, Undo};
#[cfg(verus_keep_ghost)]
use cg_pcre2_syntax::units::CodeUnit;
use vstd::prelude::*;

verus! {

// ---- The lookbehinds ----

/// A variable-length lookbehind the state model runs (VS-vlb): at `pc`,
/// outside UTF mode or of at most `btlookn::LOOKN_MAX` characters in it
/// (VS-vlb-u, `spec_vlbu::vlbu_max`), a `LookStart` behind by `min..=max` characters with
/// `min < max`, atomic (positive or negative) and not a condition, whose
/// `LookEnd` is past it. None is a `spec::look_g_at`, `spec::look_c_at`,
/// `spec_napl::look_n_at` or one-step (`spec::look1_at`) lookaround, which
/// all have one length ([`lemma_look_v_apart`]).
pub(crate) open spec fn look_v_at<U>(prog: Program<U>, pc: int) -> bool {
    &&& 0 <= pc < prog.insts@.len()
    &&& (!prog.utf || super::spec_vlbu::vlbu_max(prog, pc))
    &&& match prog.insts@[pc] {
        Inst::LookStart { look, end, cond_no } => cond_no is None && look.atomic && pc < end < prog.insts@.len()
            && prog.insts@[end as int] is LookEnd && match look.kind {
            LookKind::Behind { min, max } => min < max,
            _ => false,
        },
        _ => false,
    }
}

/// `prog` has no [`look_v_at`] lookbehind: [`vlb_step`] is `Stuck` over it
/// and no choice point is a retry ([`lemma_no_vlb`]).
pub(crate) open spec fn no_vlb<U>(prog: Program<U>) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() ==> !#[trigger] look_v_at(prog, k)
}

/// The shortest and longest lengths of the lookbehind at `pc` (0 for any
/// other instruction).
pub(crate) open spec fn behind_min<U>(prog: Program<U>, pc: int) -> int {
    match prog.insts@[pc] {
        Inst::LookStart { look, .. } => match look.kind {
            LookKind::Behind { min, .. } => min as int,
            _ => 0,
        },
        _ => 0,
    }
}

/// See [`behind_min`].
pub(crate) open spec fn behind_max<U>(prog: Program<U>, pc: int) -> int {
    match prog.insts@[pc] {
        Inst::LookStart { look, .. } => match look.kind {
            LookKind::Behind { max, .. } => max as int,
            _ => 0,
        },
        _ => 0,
    }
}

/// No [`look_v_at`] lookbehind is a lookaround of one length.
pub(crate) proof fn lemma_look_v_apart<U>(prog: Program<U>, pc: int)
    requires
        look_v_at(prog, pc),
    ensures
        !look_g_at(prog, pc),
        !look1_at(prog, pc),
        !super::spec::look_c_at(prog, pc),
        !super::spec::look_gc_at(prog, pc),
        !super::spec_napl::look_n_at(prog, pc),
        prog.insts@[pc] is LookStart,
        behind_min(prog, pc) < behind_max(prog, pc),
{
}

/// [`look_v_at`], opaque (VS-vlb part 2): what the VM's step and run
/// read of a `LookStart`, so that their contexts do not unfold it at
/// every instruction.
#[verifier::opaque]
pub(crate) open spec fn vlb_hid<U>(prog: Program<U>, pc: int) -> bool {
    look_v_at(prog, pc)
}

/// What [`vlb_hid`] says of the instruction at `pc`: a `LookStart` of no
/// other lookaround the state model runs.
pub(crate) proof fn lemma_vlb_hid<U>(prog: Program<U>, pc: int)
    ensures
        vlb_hid(prog, pc) == look_v_at(prog, pc),
        vlb_hid(prog, pc) ==> 0 <= pc < prog.insts@.len() && prog.insts@[pc] is LookStart,
        vlb_hid(prog, pc) ==> !look_g_at(prog, pc) && !super::spec::look_c_at(prog, pc) && !look1_at(prog, pc)
            && !super::spec_napl::look_n_at(prog, pc),
{
    reveal(vlb_hid);
    if look_v_at(prog, pc) {
        lemma_look_v_apart(prog, pc);
    }
}

/// In a [`vlb_prog`] program every [`vlb_hid`] lookbehind is
/// [`look_v_inst`]'s (BT-vlb's `vm::bt::bt_scan`, past its loop).
pub(crate) proof fn lemma_vlb_hid_inst<U>(prog: Program<U>)
    requires
        vlb_prog(prog),
    ensures
        forall|k: int| #[trigger] vlb_hid(prog, k) ==> look_v_inst(prog, k),
{
    reveal(vlb_hid);
}

// ---- The retry choice point ----

/// `ch` is a retry choice point (VS-vlb): a repeat's choice point whose
/// configuration is a retry's ([`retry_x`]), as a retry frame lifts
/// (`spec::lift_frame`).
pub(crate) open spec fn is_retry<U>(prog: Program<U>, ch: ChoiceC) -> bool {
    ch matches ChoiceC::Rep(x, _) && retry_x(prog, x)
}

/// The configuration `x` of a repeat's choice point is a retry's (VS-vlb):
/// its `pc` is `-2 - pc` for a [`look_v_at`] lookbehind's `LookStart` `pc`
/// ([`retry_c`]), below every instruction a repeat's choice point is at, so
/// that a retry tells itself apart from a repeat's frame by its own
/// snapshot (VS-vlb part 2, `spec::lift_frame`).
pub(crate) open spec fn retry_x<U>(prog: Program<U>, x: Config) -> bool {
    x.pc < -1 && look_v_at(prog, -2 - x.pc)
}

/// The retry choice point for the try that starts at `start` with `left`
/// shorter lengths after it, from the lookbehind's configuration `c` (its
/// `LookStart`'s): the state `c` holds, as the VM's retry frame marks the
/// trail right after `assert::open`'s entries, which write no state.
pub(crate) open spec fn retry_c(c: Config, start: int, left: int) -> ChoiceC {
    ChoiceC::Rep(moved(c, -2 - c.pc, start), left)
}

/// `stack` with the retry choice point pushed when a shorter length is
/// left (`left > 0`), as `assert::behind_open` and `assert::retry` push a
/// retry frame.
pub(crate) open spec fn push_retry(stack: Seq<ChoiceC>, c: Config, start: int, left: int) -> Seq<ChoiceC> {
    if left > 0 {
        stack.push(retry_c(c, start, left))
    } else {
        stack
    }
}

/// How many characters the lookbehind at `c` walks back outside UTF mode
/// (`assert::step_back`): its longest length, or as many as there are
/// above the floor.
pub(crate) open spec fn vlb_chars<U>(v: AttemptView<U>, c: Config, max: int) -> int {
    let room = if v.floor <= c.pos {
        c.pos - v.floor
    } else {
        0
    };
    if max <= room {
        max
    } else {
        room
    }
}

/// The choice points above index `i` of `stack` a `LookEnd`'s search for
/// its lookaround's frame walks, as `assert::find_open` counts them: every
/// one but a retry (VS-vlb). A program [`vlb_prog`] admits has no closed
/// marker to skip.
pub(crate) open spec fn walked_c<U>(prog: Program<U>, stack: Seq<ChoiceC>, i: int) -> nat
    decreases stack.len(),
{
    if stack.len() <= i + 1 || stack.len() == 0 {
        0
    } else {
        walked_c(prog, stack.drop_last(), i) + if is_retry(prog, stack.last()) {
            0nat
        } else {
            1nat
        }
    }
}

// ---- The VM's frames (part 2) ----

/// The programs whose [`look_v_at`] lookbehinds `spec::specified_cv`
/// admits (VS-vlb part 2): ones with one, that the VM's witness invariant
/// covers (`witness::wt_prog`), with no
/// recursion, no verb of any kind (`(*ACCEPT)` and `(*MARK)` among them) and no
/// `spec_napl::look_n_at` lookaround (so no closed frame). `look_g_at`
/// lookarounds and `look_c_at` conditions may be beside it. Opaque, so
/// that the contexts that carry a stack's marks do not unfold it.
#[verifier::opaque]
pub(crate) open spec fn vlb_prog<U>(prog: Program<U>) -> bool {
    &&& !no_vlb(prog)
    &&& super::witness::wt_prog(&prog)
    &&& super::spec::no_recurse(prog)
    &&& super::spec::no_verb(prog)
    &&& super::spec::no_accept(prog)
    &&& super::spec_napl::no_look_n(prog)
    &&& no_verb_any(prog)
}

/// What [`vlb_prog`] says.
pub(crate) proof fn lemma_vlb_prog<U>(prog: Program<U>)
    requires
        vlb_prog(prog),
    ensures
        !no_vlb(prog),
        super::witness::wt_prog(&prog),
        super::spec::no_recurse(prog),
        super::spec::no_verb(prog),
        super::spec::no_accept(prog),
        super::spec_napl::no_look_n(prog),
        !super::spec_napl::napl_prog(prog),
        no_verb_any(prog),
        // VS-scs: and no scan_substring program (`spec_scs::scs_prog` has
        // no variable-length lookbehind, `spec_napl::no_napl`).
        !super::spec_scs::scs_prog(prog),
{
    reveal(vlb_prog);
    reveal(super::spec_napl::napl_prog);
    reveal(super::spec_scs::scs_prog);
}

/// `prog` has no verb of any kind, named or not, `(*ACCEPT)` among them
/// (VS-vlb part 2): no verb's frame is beside [`vlb_prog`]'s lookbehinds' ones,
/// and no assertion is ended by an `(*ACCEPT)`.
pub(crate) open spec fn no_verb_any<U>(prog: Program<U>) -> bool {
    forall|k: int| 0 <= k < prog.insts@.len() ==> !(#[trigger] prog.insts@[k] is Verb)
}

/// A program with a verb at `k` is no [`vlb_prog`] one.
pub(crate) proof fn lemma_vlb_no_verb<U>(prog: Program<U>, k: int)
    requires
        0 <= k < prog.insts@.len(),
        prog.insts@[k] is Verb,
    ensures
        !vlb_prog(prog),
{
    reveal(vlb_prog);
}

/// The mark of a [`look_v_at`] lookbehind in a [`vlb_prog`] program
/// (VS-vlb part 2), which `spec::mark_ok` admits.
pub(crate) open spec fn vlb_mark<U>(prog: Program<U>, x: Config) -> bool {
    &&& look_v_at(prog, x.pc)
    &&& vlb_prog(prog)
}

/// A repeat's choice point at `x` the runs over the VM's stack keep
/// (`spec::mark_ok`, VS-vlb part 2): a retry ([`retry_x`]'s `pc` below
/// -1) is a [`look_v_at`] lookbehind's in a [`vlb_prog`] program.
pub(crate) open spec fn rep_ok<U>(prog: Program<U>, x: Config) -> bool {
    x.pc < -1 ==> look_v_at(prog, -2 - x.pc) && vlb_prog(prog)
}

/// A look frame at the `LookStart` `pc` with `aux` that is a [`look_v_at`]
/// lookbehind's in a [`vlb_prog`] program (VS-vlb part 2): its open frame
/// (`aux` 0) or a retry frame (`aux` 6 and more, `assert::RETRY`), what
/// `assert::frames_g` asks of such a frame, as `spec::mark_ok` asks of its
/// snapshot.
pub(crate) open spec fn vlb_frame<U>(prog: Program<U>, pc: int, aux: usize) -> bool {
    &&& look_v_at(prog, pc)
    &&& vlb_prog(prog)
    &&& aux == 0 || aux >= 6
}

/// [`walked_f`] counts its last frame last (VS-vlb part 2).
pub(crate) proof fn lemma_walked_f_last(s: Seq<Frame>, lo: int, hi: int)
    requires
        lo < hi,
    ensures
        walked_f(s, lo, hi) == walked_f(s, lo, hi - 1) + if s[hi - 1] matches Frame::Group { kind: GroupKind::Look, .. } {
            0nat
        } else {
            1nat
        },
    decreases hi - lo,
{
    reveal_with_fuel(walked_f, 2);
    if lo + 1 < hi {
        lemma_walked_f_last(s, lo + 1, hi);
    }
}

/// [`walked_f`] reads only the frames from `lo` up to `hi` (VS-vlb part
/// 2).
pub(crate) proof fn lemma_walked_f_ext(s: Seq<Frame>, t: Seq<Frame>, lo: int, hi: int)
    requires
        forall|j: int| lo <= j < hi ==> s[j] == t[j],
    ensures
        walked_f(s, lo, hi) == walked_f(t, lo, hi),
    decreases hi - lo,
{
    if lo < hi {
        lemma_walked_f_ext(s, t, lo + 1, hi);
    }
}

/// The frames a `LookEnd`'s scan walks above the topmost lookaround's
/// open frame `i` ([`walked_f`]) are its retry-less choice points
/// ([`walked_c`] of the snapshots, VS-vlb part 2), where the look frames
/// above it are retry frames, which `spec::mark_ok` says are a
/// [`look_v_at`] lookbehind's: a repeat's frame is at an instruction, so
/// its snapshot is no retry ([`retry_x`]).
pub(crate) proof fn lemma_walked_snaps<U>(prog: Program<U>, s: Seq<Frame>, tr: Seq<Undo>, c: Config, i: int)
    requires
        0 <= i < s.len(),
        super::spec::marks_ok(prog, super::spec::snaps(s, tr, c)),
        forall|j: int| i < j < s.len() ==> (#[trigger] s[j] matches Frame::Group { kind: GroupKind::Look, aux, .. } ==> aux >= 6),
    ensures
        walked_f(s, i + 1, s.len() as int) == walked_c(prog, super::spec::snaps(s, tr, c), i),
    decreases s.len(),
{
    let sn = super::spec::snaps(s, tr, c);
    if s.len() > i + 1 {
        let n = s.len() - 1;
        let d = s.drop_last();
        assert(super::spec::snaps(d, tr, c) =~= sn.drop_last()) by {
            assert forall|j: int| 0 <= j < d.len() implies #[trigger] super::spec::snaps(d, tr, c)[j] == sn.drop_last()[j] by {
                assert(d[j] == s[j]);
            }
        }
        super::spec::lemma_marks_ok(prog, sn);
        assert forall|j: int| i < j < d.len() implies (#[trigger] d[j] matches Frame::Group { kind: GroupKind::Look, aux, .. } ==> aux
            >= 6) by {
            assert(d[j] == s[j]);
        }
        lemma_walked_snaps(prog, d, tr, c, i);
        lemma_walked_f_last(s, i + 1, n + 1);
        lemma_walked_f_ext(s, d, i + 1, n);
        assert(sn.last() == snap_of(s[n], tr, c));
        assert(s.last() == s[n]);
        lemma_snap_retry(s[n], tr, c);
        assert(super::spec::mark_ok(prog, sn.last()));
    }
}

/// With no closed frame, the frames above `spec_napl::fr_top`'s are passed
/// over (`spec::frame_passed`, VS-vlb part 2): a look frame among them is
/// a retry frame.
pub(crate) proof fn lemma_fr_top_above(s: Seq<Frame>, i: int)
    requires
        0 <= i < s.len(),
        super::spec_napl::fr_top(s, true) == i,
        forall|j: int| 0 <= j < s.len() ==> !super::witness::closed_look(#[trigger] s[j]),
        // VS-scs: and no scan-substring restore frame.
        forall|j: int| 0 <= j < s.len() ==> !(#[trigger] s[j] matches Frame::Group { kind: GroupKind::Look, aux, .. } && super::assert::scs_frame(aux)),
    ensures
        forall|j: int|
            i < j < s.len() ==> (#[trigger] s[j] matches Frame::Group { kind: GroupKind::Look, aux, .. } ==> aux >= 6),
    decreases s.len(),
{
    let n = s.len() - 1;
    assert(s.last() == s[n]);
    assert(!super::witness::closed_look(s[n]));
    if i < n {
        let d = s.drop_last();
        assert(super::spec::frame_passed(s.last(), true));
        assert forall|j: int| 0 <= j < d.len() implies !super::witness::closed_look(#[trigger] d[j]) by {
            assert(d[j] == s[j]);
        }
        assert forall|j: int| 0 <= j < d.len() implies !(#[trigger] d[j] matches Frame::Group { kind: GroupKind::Look, aux, .. } && super::assert::scs_frame(aux)) by {
            assert(d[j] == s[j]);
        }
        lemma_fr_top_above(d, i);
        assert forall|j: int| i < j < s.len() implies (#[trigger] s[j] matches Frame::Group { kind: GroupKind::Look, aux, .. }
            ==> aux >= 6) by {
            if j < n {
                assert(d[j] == s[j]);
            }
        }
    }
}

/// A retry frame's snapshot is the retry choice point of its `LookStart`
/// (VS-vlb part 2, `spec::lift_frame`), at `-2 - pc` ([`retry_x`]), with
/// its `pos` as its position and the lengths left as its count; an open
/// look frame's is a mark at its `pc`.
pub(crate) proof fn lemma_snap_retry(f: Frame, tr: Seq<Undo>, c: Config)
    ensures
        f matches Frame::Group { kind, aux, .. } && kind == GroupKind::Look && aux >= 6 ==> (snap_of(f, tr, c)
            matches ChoiceC::Rep(x, left) && x.pc == -2 - f->Group_pc as int && x.pos == f->Group_pos as int && left
            == f->Group_aux - 6),
        f matches Frame::Group { kind, aux, .. } && kind == GroupKind::Look && aux == 0 ==> (snap_of(f, tr, c)
            matches ChoiceC::Mark(x, _) && x.pc == f->Group_pc as int),
{
}

/// In a program with no [`look_v_at`] lookbehind, a frame whose snapshot
/// `spec::mark_ok` admits is no retry frame (VS-vlb part 2): its
/// snapshot would be a retry ([`rep_ok`]).
pub(crate) proof fn lemma_no_retry_frame<U>(prog: Program<U>, f: Frame, tr: Seq<Undo>, c: Config)
    requires
        super::spec::mark_ok(prog, snap_of(f, tr, c)),
        no_vlb(prog),
    ensures
        !(f matches Frame::Group { kind, aux, .. } && kind == GroupKind::Look && aux >= 6),
{
    lemma_snap_retry(f, tr, c);
    if vlb_prog(prog) {
        lemma_vlb_prog(prog);
    }
}

/// `f` is a retry frame (VS-vlb part 2): a look frame with `aux` 6 or
/// more (`assert::RETRY`).
pub(crate) open spec fn retry_frame(f: Frame) -> bool {
    f matches Frame::Group { kind, aux, .. } && kind == GroupKind::Look && aux >= 6
}

/// The frames of `s` from `lo` up to `hi` that are no look frame (VS-vlb
/// part 2): the frames `assert::find_open` charges as walked when no
/// closed frame is among them, as a `LookEnd` whose lookbehind's body
/// ended elsewhere charges them ([`walked_c`] over their snapshots).
pub(crate) open spec fn walked_f(s: Seq<Frame>, lo: int, hi: int) -> nat
    decreases hi - lo,
{
    if lo >= hi {
        0
    } else {
        (if s[lo] matches Frame::Group { kind: GroupKind::Look, .. } {
            0nat
        } else {
            1nat
        }) + walked_f(s, lo + 1, hi)
    }
}

// ---- The step ----

/// What the state model does for a variable-length lookbehind (VS-vlb)
/// from `c` over `stack`, where `spec::group_step`, `spec::cond_step` and
/// `spec_napl::napl_step` are `Stuck`:
///
/// - The `LookStart` of a [`look_v_at`] lookbehind walks back
///   [`vlb_chars`] characters. With fewer than its shortest length the
///   body cannot match: a negative one goes on past its `LookEnd`, a
///   positive one backtracks. Otherwise it pushes a mark that holds where
///   it started, then, with a shorter length left, the retry choice point
///   ([`push_retry`]), and goes on into its body at the walk's end.
/// - A `LookEnd` whose topmost lookaround's mark (`spec::top_mark`) is a
///   [`look_v_at`] lookbehind's that it ends: where the body ended
///   elsewhere than the mark's position it backtracks with the stack kept
///   (into the body, then the next length); otherwise it cuts the stack to
///   below the mark, and a positive one goes on past the `LookEnd` at the
///   mark's position, a negative one backtracks.
///
/// Opaque: the runs over a program with no such lookbehind take it as
/// `Stuck` ([`lemma_no_vlb`]).
#[verifier::opaque]
pub(crate) open spec fn vlb_step<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>) -> GroupNext {
    match prog.insts@[c.pc] {
        Inst::LookStart { look, end, .. } => if look_v_at(prog, c.pc) {
            let (start, chars) = super::spec_vlbu::vlb_walk(prog, v, c, behind_max(prog, c.pc));
            let min = behind_min(prog, c.pc);
            if chars < min {
                if look.negated {
                    GroupNext::Go(moved(c, end as int + 1, c.pos), stack)
                } else {
                    GroupNext::Back(stack)
                }
            } else {
                GroupNext::Go(
                    moved(c, c.pc + 1, start),
                    push_retry(stack.push(ChoiceC::Mark(c, MarkKind::Look)), c, start, chars - min),
                )
            }
        } else {
            GroupNext::Stuck
        },
        Inst::LookEnd => {
            let i = top_mark(stack, true);
            if 0 <= i < stack.len() {
                match stack[i] {
                    ChoiceC::Mark(m, _) => if look_v_at(prog, m.pc) && prog.insts@[m.pc]->end as int == c.pc {
                        if c.pos != m.pos {
                            GroupNext::Back(stack)
                        } else if mark_neg(prog, m, MarkKind::Look) {
                            GroupNext::Back(stack.subrange(0, i))
                        } else {
                            GroupNext::Go(moved(c, c.pc + 1, m.pos), stack.subrange(0, i))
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

/// The fuel [`vlb_step`] takes from `c` over `stack` (VS-vlb): one, and
/// [`vlb_extra`] more.
pub(crate) open spec fn vlb_cost<U>(prog: Program<U>, c: Config, stack: Seq<ChoiceC>) -> nat {
    1 + vlb_extra(prog, c, stack)
}

/// What [`vlb_cost`] adds to a step's fuel (VS-vlb): one for a
/// `LookStart`, which pushes the open frame with two trail entries and a
/// retry frame (two steps' worth of frames, `Machine::step_charged_np`);
/// for a `LookEnd` whose body ended elsewhere than its [`look_v_at`]
/// mark's position, the choice points its search walked ([`walked_c`]),
/// each charged as a match call (`assert::look_end`); none otherwise.
/// Opaque, so that the runs that unfold `spec::vm_run_cv` do not unfold
/// [`walked_c`].
#[verifier::opaque]
pub(crate) open spec fn vlb_extra<U>(prog: Program<U>, c: Config, stack: Seq<ChoiceC>) -> nat {
    match prog.insts@[c.pc] {
        Inst::LookStart { .. } => 1,
        Inst::LookEnd => {
            let i = top_mark(stack, true);
            if 0 <= i < stack.len() && (stack[i] matches ChoiceC::Mark(m, _) && look_v_at(prog, m.pc) && m.pos != c.pos) {
                walked_c(prog, stack, i)
            } else {
                0
            }
        },
        _ => 0,
    }
}

/// Backtracking onto the retry choice point `x`, `left` (VS-vlb), with
/// `below` the stack under it, as `assert::retry`: the lookbehind's mark
/// must be on top of `below` (the VM's open frame, else an internal error,
/// `Stuck`); the next try starts a character later (`None` at the end of
/// the subject, which goes on backtracking), and goes on backtracking with
/// no length left or past the mark's position. Otherwise it pushes the
/// next retry choice point while a length is left after this one, and
/// goes on into the body at the new start. Each test is the VM's, so that
/// the step needs no invariant to be stated.
#[verifier::opaque]
pub(crate) open spec fn retry_step<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, x: Config, left: int, below: Seq<ChoiceC>) -> GroupNext {
    if below.len() > 0 && (below.last() matches ChoiceC::Mark(_, k) && k is Look) {
        let o = snap(below.last());
        if x.pos >= v.s.len() {
            GroupNext::Back(below)
        } else {
            let next = super::spec_vlbu::vlb_next(prog, v, x.pos);
            if left <= 0 || next > o.pos {
                GroupNext::Back(below)
            } else {
                GroupNext::Go(moved(x, -1 - x.pc, next), push_retry(below, moved(x, -2 - x.pc, x.pos), next, left - 1))
            }
        }
    } else {
        GroupNext::Stuck
    }
}

/// A retry's `pc` ([`retry_x`], below -1) is no repeat's: every repeat's
/// backtracking step is `Stuck` there, so a run with no retry arm
/// (`spec::vm_back_c`, and `spec::vm_back_cs` outside `spec::rv_verbs`)
/// ends at one.
pub(crate) proof fn lemma_retry_not_rep<U: CodeUnit>(prog: Program<U>, s: Seq<U>, wf: int, pc: int, pos: int, aux: int)
    requires
        pc < -1,
    ensures
        !super::spec::rep_local(prog, pc),
        !super::xrep::xg_rep(prog, pc),
        !super::nlrep::nl_rep(prog, pc),
        super::spec::rep_back(prog, s, pc, pos, aux) is Stuck,
        super::xrep::xrep_back(prog, s, wf, pc, pos, aux) is Stuck,
        super::nlrep::nrep_back(prog, s, pc, pos, aux) is Stuck,
{
    reveal(super::spec::rep_local);
}

/// A [`look_v_at`] lookbehind in a [`vlb_prog`] program (VS-vlb part 2):
/// the variable-length lookbehinds `spec::specified_cv` admits.
pub(crate) open spec fn look_v_inst<U>(prog: Program<U>, i: int) -> bool {
    look_v_at(prog, i) && vlb_prog(prog)
}

/// A [`look_v_at`] lookbehind of a `spec::specified_cv` program is in a
/// [`vlb_prog`] one (VS-vlb part 2): what `spec::mark_ok` asks of its
/// mark and its retries.
pub(crate) proof fn lemma_specified_cv_vlb<U>(prog: Program<U>, pc: int)
    requires
        super::spec::specified_cv(prog),
        look_v_at(prog, pc),
    ensures
        vlb_prog(prog),
{
    super::spec::lemma_specified_cv_at(prog, pc);
}

/// A [`look_v_at`] lookbehind of a `spec::specified_cm` program
/// (VS-mark-b, part 2g) is in a [`vlb_prog`] one, which has no verb
/// ([`lemma_vlb_no_verb`]), so no mark-setting one: the program is one
/// `spec::specified_cv` admits, where the state model's invariants give
/// their `vm_run_cv` equations.
pub(crate) proof fn lemma_specified_cm_vlb<U>(prog: Program<U>, pc: int)
    requires
        super::spec::specified_cm(prog) || super::spec::specified_cv(prog),
        look_v_at(prog, pc),
    ensures
        vlb_prog(prog),
        super::spec::no_mark(prog),
        super::spec::specified_cv(prog),
{
    super::spec::lemma_specified_cv_cm(prog);
    super::spec::lemma_specified_cm_at(prog, pc);
    if !super::spec::no_mark(prog) {
        lemma_vlb_prog_m(prog);
    }
    super::spec::lemma_specified_cv_cm(prog);
}

/// A program with a mark-setting verb is no [`vlb_prog`] one (VS-mark-b,
/// part 2g): a mark-setting verb is a verb ([`lemma_vlb_no_verb`]).
pub(crate) proof fn lemma_vlb_prog_m<U>(prog: Program<U>)
    requires
        !super::spec::no_mark(prog),
    ensures
        !vlb_prog(prog),
{
    let k = choose|k: int| 0 <= k < prog.insts@.len() && !(#[trigger] super::spec::mark_name(prog, k) is None);
    lemma_vlb_no_verb(prog, k);
}

/// A repeat's choice point is at an instruction, so no retry
/// ([`retry_x`]): for the proofs that read `spec::vm_back_cv`'s or
/// `spec::vm_back_cs`'s repeat arm.
pub(crate) proof fn lemma_rep_not_retry<U>(prog: Program<U>, pc: int)
    ensures
        super::spec::rep_local(prog, pc) ==> 0 <= pc,
        super::xrep::xg_rep(prog, pc) ==> 0 <= pc,
        super::nlrep::nl_rep(prog, pc) ==> 0 <= pc,
        0 <= pc < prog.insts@.len() && prog.insts@[pc] is RepeatOne ==> 0 <= pc,
{
    reveal(super::spec::rep_local);
}

/// `spec::lemma_back_cs`'s retry (VS-vlb), in a prover of its own: in a
/// program with `spec::rv_verbs` both runs take it
/// (`spec::lemma_back_cs_nv`); with none, `spec_napl::napl_cs` leaves no
/// [`look_v_at`] lookbehind, or `spec::vm_back_cs`, which takes no retry
/// there, ends at it.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_back_cs_retry<U: CodeUnit>(
    prog: Program<U>,
    ctx: Seq<int>,
    v: AttemptView<U>,
    stack: Seq<ChoiceC>,
    fuel: nat,
)
    requires
        stack.len() > 0,
        fuel > 0,
        stack.last() matches ChoiceC::Rep(x, _) && retry_x(prog, x),
        super::spec::ctx_ok(prog, ctx),
        (super::spec::no_xg(prog) && super::spec_napl::napl_cs(prog) && super::spec::no_co(prog))
            || super::spec::vm_back_cs(prog, ctx, v, stack, fuel) is Some,
        // VS-scs: no restore marker (`spec::lemma_back_cs_nv`).
        super::spec_scs::no_rs(stack),
    ensures
        super::spec::vm_back_cs(prog, ctx, v, stack, fuel) == super::spec::vm_back_cv(prog, v, stack, fuel),
{
    if let ChoiceC::Rep(x, aux) = stack.last() {
        lemma_retry_not_rep(prog, v.s, v.floor, x.pc, x.pos, aux);
        if super::spec::rv_verbs(prog) {
            super::spec::lemma_back_cs_nv(prog, ctx, v, stack, fuel);
        } else {
            reveal_with_fuel(super::spec::vm_back_cs, 1);
            reveal_with_fuel(super::spec::vm_rep_cs, 1);
            assert(stack.last() == ChoiceC::Rep(x, aux));
            assert(!(super::spec::rv_verbs(prog) && retry_x(prog, x)));
            assert(super::spec::vm_back_cs(prog, ctx, v, stack, fuel) == super::spec::vm_rep_cs(
                prog, ctx, v, x, super::nlrep::nrep_back(prog, v.s, x.pc, x.pos, aux), stack.drop_last(), (fuel - 1) as nat));
            assert(super::spec::vm_back_cs(prog, ctx, v, stack, fuel) is None);
            assert(!super::spec_napl::no_napl(prog));
        }
    }
}

/// Backtracking onto a retry choice point ([`retry_x`]) is [`retry_step`]
/// over the stack below it, for a step's fuel (VS-vlb part 2).
pub(crate) proof fn lemma_back_cv_retry<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, stack: Seq<ChoiceC>, k: nat)
    requires
        stack.len() > 0,
        stack.last() matches ChoiceC::Rep(x, _) && retry_x(prog, x),
    ensures
        stack.last() matches ChoiceC::Rep(x, aux) ==> super::spec::vm_back_cv(prog, v, stack, k + 1) == match retry_step(
            prog,
            v,
            x,
            aux,
            stack.drop_last(),
        ) {
            GroupNext::Go(n, st) => super::spec::vm_run_cv(prog, v, n, st, k),
            GroupNext::Back(st) => super::spec::vm_back_cv(prog, v, st, k),
            GroupNext::Stuck => None,
        },
{
    reveal_with_fuel(super::spec::vm_back_cv, 1);
    if let ChoiceC::Rep(x, aux) = stack.last() {
        assert(retry_x(prog, x));
        assert(stack.len() > 0);
        let d = stack.drop_last();
        let f = (k + 1) as nat;
        assert(f != 0);
        assert((f - 1) as nat == k);
        match retry_step(prog, v, x, aux, d) {
            GroupNext::Go(n, st) => {
                reveal_with_fuel(super::spec::vm_run_cv, 1);
                assert(super::spec::vm_back_cv(prog, v, stack, f) == super::spec::vm_run_cv(prog, v, n, st, k));
            },
            GroupNext::Back(st) => {
                assert(super::spec::vm_back_cv(prog, v, stack, f) == super::spec::vm_back_cv(prog, v, st, k));
            },
            GroupNext::Stuck => {
                assert(super::spec::vm_back_cv(prog, v, stack, f) is None);
            },
        }
    }
}

/// `spec::vm_run_cv` at a [`look_v_at`] lookbehind's `LookStart` (VS-vlb
/// part 2): [`vlb_step`]'s, for its two steps' fuel ([`vlb_cost`]); with
/// one step's, the run has not ended.
pub(crate) proof fn lemma_run_cv_vlb_start<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, k: nat)
    requires
        look_v_at(prog, c.pc),
    ensures
        vlb_cost(prog, c, stack) == 2,
        super::spec::vm_run_cv(prog, v, c, stack, 1) is None,
        super::spec::vm_run_cv(prog, v, c, stack, k + 2) == match vlb_step(prog, v, c, stack) {
            GroupNext::Go(n, st) => super::spec::vm_run_cv(prog, v, n, st, k),
            GroupNext::Back(st) => super::spec::vm_back_cv(prog, v, st, k),
            GroupNext::Stuck => None,
        },
{
    lemma_look_v_apart(prog, c.pc);
    reveal(vlb_extra);
    reveal(super::spec_napl::napl_step);
    assert(super::spec::group_step(prog, v, c, stack) is Stuck);
    assert(super::spec::cond_step(prog, v, c, stack) is Stuck);
    assert(super::spec_napl::napl_step(prog, v, c, stack) is Stuck);
    // VS-scs: the step is no scan_substring's (`vm_run_cv` takes one only
    // where `vlb_step` is `Stuck`).
    assert(!(vlb_step(prog, v, c, stack) is Stuck)) by {
        reveal(vlb_step);
    }
    super::spec_napl::lemma_run_cv_napl(prog, v, c, stack, k);
    assert(super::spec::vm_run_cv(prog, v, c, stack, 1) is None) by {
        reveal_with_fuel(super::spec::vm_run_cv, 1);
        assert(super::spec::verb_kind(prog, c.pc) is None);
        assert(!super::spec::accept_at(prog, c.pc));
        assert(!super::spec::local_item(prog.insts@[c.pc]));
        assert(!super::spec::state_inst(prog.insts@[c.pc]));
    }
}

/// `spec::vm_run_cv` at a `LookEnd` whose topmost lookaround's mark `i`
/// (found by `spec::top_mark` and by `spec_napl::top_open` alike, no
/// closed marker above it) is a [`look_v_at`] lookbehind's it ends (VS-vlb
/// part 2): [`vlb_step`]'s, for [`vlb_cost`]'s fuel, one and, where the
/// body ended elsewhere than the mark's position, [`walked_c`] more; with
/// a step's less, the run has not ended.
pub(crate) proof fn lemma_run_cv_vlb_end<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    i: int,
    k: nat,
)
    requires
        0 <= c.pc < prog.insts@.len(),
        prog.insts@[c.pc] is LookEnd,
        0 <= i < stack.len(),
        top_mark(stack, true) == i,
        super::spec_napl::top_open(stack, true) == i,
        stack[i] matches ChoiceC::Mark(m, _) && look_v_at(prog, m.pc) && prog.insts@[m.pc]->end as int == c.pc,
    ensures
        ({
            let m = snap(stack[i]);
            let cost = vlb_cost(prog, c, stack);
            &&& cost == 1 + if c.pos != m.pos {
                walked_c(prog, stack, i)
            } else {
                0
            }
            &&& super::spec::vm_run_cv(prog, v, c, stack, (cost - 1) as nat) is None
            &&& super::spec::vm_run_cv(prog, v, c, stack, k + cost) == if c.pos != m.pos {
                super::spec::vm_back_cv(prog, v, stack, k)
            } else if mark_neg(prog, m, MarkKind::Look) {
                super::spec::vm_back_cv(prog, v, stack.subrange(0, i), k)
            } else {
                super::spec::vm_run_cv(prog, v, moved(c, c.pc + 1, m.pos), stack.subrange(0, i), k)
            }
        }),
{
    reveal(vlb_extra);
    reveal(vlb_step);
    reveal(super::spec_napl::napl_step);
    let m = snap(stack[i]);
    lemma_look_v_apart(prog, m.pc);
    assert(super::spec::group_step(prog, v, c, stack) is Stuck);
    assert(super::spec::cond_step(prog, v, c, stack) is Stuck);
    assert(super::spec_napl::napl_step(prog, v, c, stack) is Stuck);
    let cost = vlb_cost(prog, c, stack);
    assert(!super::spec::local_item(prog.insts@[c.pc]) && !super::spec::state_inst(prog.insts@[c.pc]));
    assert(!look1_at(prog, c.pc));
    assert(super::spec::verb_kind(prog, c.pc) is None);
    assert(!super::spec::accept_at(prog, c.pc));
    super::spec::lemma_run_cv_group(prog, v, c, stack, (k + cost - 1) as nat);
    if cost >= 2 {
        super::spec::lemma_run_cv_group(prog, v, c, stack, (cost - 2) as nat);
    } else {
        reveal_with_fuel(super::spec::vm_run_cv, 1);
    }
}

/// `spec::vm_run_cv` where [`vlb_step`] is not `Stuck` (VS-vlb part 2), in
/// a stack whose topmost open lookaround's mark is its topmost mark (no
/// closed marker above it): [`vlb_step`]'s for [`vlb_cost`]'s fuel, and no
/// answer with less.
pub(crate) proof fn lemma_run_cv_vlb<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>, fuel: nat)
    requires
        0 <= c.pc < prog.insts@.len(),
        !(vlb_step(prog, v, c, stack) is Stuck),
        super::spec_napl::top_open(stack, true) == top_mark(stack, true),
    ensures
        super::spec::vm_run_cv(prog, v, c, stack, fuel) == if fuel >= vlb_cost(prog, c, stack) {
            match vlb_step(prog, v, c, stack) {
                GroupNext::Go(n, st) => super::spec::vm_run_cv(prog, v, n, st, (fuel - vlb_cost(prog, c, stack)) as nat),
                GroupNext::Back(st) => super::spec::vm_back_cv(prog, v, st, (fuel - vlb_cost(prog, c, stack)) as nat),
                GroupNext::Stuck => None,
            }
        } else {
            None
        },
{
    reveal(vlb_step);
    if prog.insts@[c.pc] is LookStart {
        // Two steps' fuel, as `lemma_run_cv_vlb_start` says.
        if fuel >= 2 {
            lemma_run_cv_vlb_start(prog, v, c, stack, (fuel - 2) as nat);
        } else if fuel == 1 {
            lemma_run_cv_vlb_start(prog, v, c, stack, 0);
        } else {
            reveal_with_fuel(super::spec::vm_run_cv, 1);
        }
    } else {
        reveal(super::spec_napl::napl_step);
        let m = snap(stack[top_mark(stack, true)]);
        lemma_look_v_apart(prog, m.pc);
        assert(super::spec::group_step(prog, v, c, stack) is Stuck);
        assert(super::spec::cond_step(prog, v, c, stack) is Stuck);
        assert(super::spec_napl::napl_step(prog, v, c, stack) is Stuck);
        if fuel > 0 {
            super::spec::lemma_run_cv_group(prog, v, c, stack, (fuel - 1) as nat);
        } else {
            reveal_with_fuel(super::spec::vm_run_cv, 1);
        }
    }
}

/// A `spec::specified_cg` program has no [`look_v_at`] lookbehind (VS-vlb
/// part 2): it is no [`vlb_prog`] one, and (through [`no_vlb`]) no choice
/// point is a retry ([`retry_x`]), so the bridges over its runs read every
/// `Rep` as a repeat's.
pub(crate) proof fn lemma_cg_no_vlb<U>(prog: Program<U>)
    requires
        super::spec::specified_cg(prog),
    ensures
        no_vlb(prog),
        !vlb_prog(prog),
{
    super::spec::lemma_specified_cg_cv(prog);
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !#[trigger] look_v_at(prog, k) by {}
    reveal(vlb_prog);
}

// ---- Programs with none ----

/// Over a program with no [`look_v_at`] lookbehind, [`vlb_step`] is
/// `Stuck` and no choice point is a retry: the runs over such programs
/// are as they were.
pub(crate) proof fn lemma_no_vlb<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>)
    requires
        no_vlb(prog),
        0 <= c.pc < prog.insts@.len(),
    ensures
        vlb_step(prog, v, c, stack) is Stuck,
        forall|ch: ChoiceC| !#[trigger] is_retry(prog, ch),
{
    reveal(vlb_step);
    assert(!look_v_at(prog, c.pc));
    if prog.insts@[c.pc] is LookEnd {
        let i = top_mark(stack, true);
        if 0 <= i < stack.len() {
            if let ChoiceC::Mark(m, _) = stack[i] {
                if look_v_at(prog, m.pc) {
                    assert(!look_v_at(prog, m.pc));
                }
            }
        }
    }
    assert forall|ch: ChoiceC| !#[trigger] is_retry(prog, ch) by {
        if let ChoiceC::Rep(x, _) = ch {
            if retry_x(prog, x) {
                assert(!retry_x(prog, x));
            }
        }
    }
}

/// [`lemma_no_vlb`] at any configuration: where it is no instruction's,
/// only that no choice point is a retry.
pub(crate) proof fn lemma_no_vlb_any<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>)
    requires
        no_vlb(prog),
    ensures
        0 <= c.pc < prog.insts@.len() ==> vlb_step(prog, v, c, stack) is Stuck,
        forall|ch: ChoiceC| !#[trigger] is_retry(prog, ch),
{
    if 0 <= c.pc < prog.insts@.len() {
        lemma_no_vlb(prog, v, c, stack);
    } else {
        assert forall|ch: ChoiceC| !#[trigger] is_retry(prog, ch) by {
            if let ChoiceC::Rep(x, _) = ch {
                if retry_x(prog, x) {
                    assert(!retry_x(prog, x));
                }
            }
        }
    }
}

/// A program with no group (`spec::no_group`) has no [`look_v_at`]
/// lookbehind, so [`lemma_no_vlb`]'s facts hold of it.
pub(crate) proof fn lemma_no_group_vlb<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>)
    requires
        super::spec::no_group(prog),
        0 <= c.pc < prog.insts@.len(),
    ensures
        vlb_step(prog, v, c, stack) is Stuck,
        no_vlb(prog),
        forall|ch: ChoiceC| !#[trigger] is_retry(prog, ch),
{
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !#[trigger] look_v_at(prog, k) by {
        assert(!(prog.insts@[k] is AtomicStart));
    }
    lemma_no_vlb(prog, v, c, stack);
}

/// A program with no lookaround `spec_napl::napl_step` or [`vlb_step`] runs
/// (`spec_napl::no_napl`) has no [`look_v_at`] lookbehind, so
/// [`lemma_no_vlb`]'s facts hold of it.
pub(crate) proof fn lemma_no_napl_vlb<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, stack: Seq<ChoiceC>)
    requires
        super::spec_napl::no_napl(prog),
    ensures
        0 <= c.pc < prog.insts@.len() ==> vlb_step(prog, v, c, stack) is Stuck,
        no_vlb(prog),
        forall|ch: ChoiceC| !#[trigger] is_retry(prog, ch),
{
    assert forall|k: int| 0 <= k < prog.insts@.len() implies !#[trigger] look_v_at(prog, k) by {}
    if 0 <= c.pc < prog.insts@.len() {
        lemma_no_vlb(prog, v, c, stack);
    } else {
        assert forall|ch: ChoiceC| !#[trigger] is_retry(prog, ch) by {
            if let ChoiceC::Rep(x, _) = ch {
                if retry_x(prog, x) {
                    assert(!retry_x(prog, x));
                }
            }
        }
    }
}

/// An example (VS-vlb): `(?<=a?)`'s shape with a body of one unit, as
/// `LookStart (behind 0..=1); AnyUnit; LookEnd; Match`, outside UTF mode,
/// at position 1 over a floor of 0. The `LookStart` pushes its mark and
/// the retry for the empty length, and goes into the body one unit back.
/// A `LookEnd` back at 1 cuts both and goes on there; one anywhere else
/// backtracks with the stack kept, charging nothing for the retry it
/// walks past. The retry tries the empty length at 1, with no retry left
/// after it. A step that moved back by the longest length only, as a
/// fixed-length lookbehind's does, would leave no retry to try.
pub(crate) proof fn lemma_vlb_example<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config)
    requires
        prog.insts@ == seq![
            Inst::LookStart {
                look: super::prog::Look { kind: LookKind::Behind { min: 0, max: 1 }, negated: false, atomic: true },
                end: 2,
                cond_no: None,
            },
            Inst::AnyUnit,
            Inst::LookEnd,
            Inst::Match,
        ],
        !prog.utf,
        c.pc == 0,
        c.pos == 1,
        v.floor == 0,
        v.s.len() == 1,
    ensures
        look_v_at(prog, 0),
        ({
            let st = seq![ChoiceC::Mark(c, MarkKind::Look), retry_c(c, 0, 1)];
            let e = moved(c, 2, 1);
            let b = moved(c, 2, 0);
            &&& vlb_step(prog, v, c, Seq::<ChoiceC>::empty()) == GroupNext::Go(moved(c, 1, 0), st)
            &&& vlb_step(prog, v, e, st) == GroupNext::Go(moved(e, 3, 1), Seq::<ChoiceC>::empty())
            &&& vlb_step(prog, v, b, st) == GroupNext::Back(st)
            &&& vlb_cost(prog, b, st) == 1
            &&& retry_step(prog, v, moved(c, -2, 0), 1, seq![ChoiceC::Mark(c, MarkKind::Look)]) == GroupNext::Go(
                moved(c, 1, 1),
                seq![ChoiceC::Mark(c, MarkKind::Look)],
            )
        }),
{
    reveal(vlb_step);
    reveal(retry_step);
    reveal(vlb_extra);
    reveal(super::spec_vlbu::vlb_walk);
    assert(look_v_at(prog, 0));
    let st = seq![ChoiceC::Mark(c, MarkKind::Look), retry_c(c, 0, 1)];
    assert(Seq::<ChoiceC>::empty().push(ChoiceC::Mark(c, MarkKind::Look)).push(retry_c(c, 0, 1)) =~= st);
    reveal_with_fuel(top_mark, 3);
    assert(st.drop_last() =~= seq![ChoiceC::Mark(c, MarkKind::Look)]);
    assert(top_mark(st, true) == 0);
    assert(st.subrange(0, 0) =~= Seq::<ChoiceC>::empty());
    assert(is_retry(prog, st.last()));
    reveal_with_fuel(walked_c, 3);
    assert(walked_c(prog, st, 0) == 0);
}

/// The program the compiler makes for `(?<=ab?)c` outside UTF mode
/// (`tests::the_compiler_s_vlb_example_program`): `LookStart (behind
/// 1..=2); Char a; RepeatOne 0..=1; Char b; LookEnd; Char c; Match`.
pub(crate) open spec fn vlb_example_insts() -> Seq<Inst> {
    seq![
        Inst::LookStart {
            look: super::prog::Look { kind: LookKind::Behind { min: 1, max: 2 }, negated: false, atomic: true },
            end: 4,
            cond_no: None,
        },
        Inst::Char(97),
        Inst::RepeatOne { min: 0, max: 1, mode: super::prog::RepeatMode::Greedy },
        Inst::Char(98),
        Inst::LookEnd,
        Inst::Char(99),
        Inst::Match,
    ]
}

/// The admitted set is not empty (VS-vlb part 2): the program the
/// compiler makes for `(?<=ab?)c` outside UTF mode
/// ([`vlb_example_insts`]) has a [`look_v_at`] lookbehind at 0, is
/// [`vlb_prog`] (the witness invariant's, `witness::wt_prog` with its
/// closed body, among it) and is `spec::specified_cv`, its `LookStart`
/// through [`look_v_inst`].
pub(crate) proof fn lemma_vlb_compiled<U>(prog: Program<U>)
    requires
        prog.insts@ == vlb_example_insts(),
        !prog.utf,
    ensures
        look_v_at(prog, 0),
        look_v_inst(prog, 0),
        vlb_prog(prog),
        super::spec::specified_cv(prog),
{
    use super::witness::{body_end, bodies_closed, excluded, in_body, is_accept, plain_look, succ, wt_prog};
    let p = prog.insts@;
    assert(look_v_at(prog, 0));
    // The witness invariant's programs: no excluded instruction, and the
    // lookbehind's body (1..=4) keeps control inside it.
    assert forall|k: int| 0 <= k < p.len() implies !excluded(#[trigger] p[k]) by {}
    assert forall|s: int| 0 <= s < p.len() && plain_look(#[trigger] p[s]) implies s < body_end(p[s]) < p.len()
        && p[body_end(p[s])] is LookEnd by {
        assert(s == 0);
    }
    assert forall|s: int, k: int, t: int|
        0 <= s < p.len() && plain_look(p[s]) && #[trigger] in_body(&prog, s, k) && k < p.len() && !is_accept(p[k])
            && #[trigger] succ(&prog, k, t) implies in_body(&prog, s, t) by {
        assert(s == 0);
        assert(1 <= k <= 4);
    }
    assert forall|s: int, k: int|
        0 <= s < p.len() && plain_look(p[s]) && #[trigger] in_body(&prog, s, k) && k < p.len() && plain_look(
            p[k],
        ) implies body_end(p[k]) < body_end(p[s]) by {
        assert(s == 0);
        assert(1 <= k <= 4);
    }
    assert(bodies_closed(&prog));
    assert(wt_prog(&prog)) by {
        reveal(wt_prog);
    }
    // No recursion, no verb of any kind, no non-atomic lookaround.
    assert forall|k: int| 0 <= k < p.len() implies !super::spec::recurse_inst(#[trigger] p[k]) by {}
    assert forall|k: int| 0 <= k < p.len() implies #[trigger] super::spec::verb_kind(prog, k) is None by {}
    assert forall|k: int| 0 <= k < p.len() implies !#[trigger] super::spec::accept_at(prog, k) by {}
    assert forall|k: int| 0 <= k < p.len() implies !#[trigger] super::spec_napl::look_n_at(prog, k) by {}
    assert forall|k: int| 0 <= k < p.len() implies !(#[trigger] p[k] is Verb) by {}
    assert(!no_vlb(prog));
    assert(vlb_prog(prog)) by {
        reveal(vlb_prog);
    }
    // Every instruction is one `specified_cv` admits.
    assert(super::spec::rep_local(prog, 2)) by {
        reveal(super::spec::rep_local);
    }
    assert(super::spec::group_inst(prog, 4));
    assert forall|i: int| 0 <= i < p.len() implies (super::spec::specified_inst(#[trigger] p[i]) || i == 0 || i == 4)
        && (p[i] is RepeatOne ==> i == 2) by {}
    assert(super::spec::specified_cv(prog)) by {
        reveal(super::spec::specified_cv);
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::super::prog::{Inst, Look, LookKind, RepeatMode};

    /// `spec_vlb::lemma_vlb_compiled`'s program is the one the compiler
    /// makes for `(?<=ab?)c` outside UTF mode (`vlb_example_insts`).
    #[test]
    fn the_compiler_s_vlb_example_program() {
        let re = crate::regex::Regex::new(
            &b"(?<=ab?)c"[..],
            &crate::options::CompileOptions::default(),
        )
        .unwrap();
        let prog = re.program().vm().unwrap().as_program();
        assert!(!prog.utf);
        assert_eq!(
            prog.insts,
            vec![
                Inst::LookStart {
                    look: Look {
                        kind: LookKind::Behind { min: 1, max: 2 },
                        negated: false,
                        atomic: true,
                    },
                    end: 4,
                    cond_no: None,
                },
                Inst::Char(97),
                Inst::RepeatOne {
                    min: 0,
                    max: 1,
                    mode: RepeatMode::Greedy,
                },
                Inst::Char(98),
                Inst::LookEnd,
                Inst::Char(99),
                Inst::Match,
            ]
        );
    }
}
