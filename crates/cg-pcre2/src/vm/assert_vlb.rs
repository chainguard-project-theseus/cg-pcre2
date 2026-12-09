//! VS-vlb part 2: the VM's steps for a variable-length lookbehind
//! (`spec_vlb::look_v_at`) as the state model's `spec_vlb::vlb_step` and
//! `spec_vlb::retry_step` say. A child module of `assert`, so that its
//! lemmas read the module's private steps and specs as they are.
//!
//! - [`vlb_ended`]: what a `LookEnd` does when the topmost lookaround's
//!   open frame is a variable-length lookbehind's: where the body ended
//!   elsewhere than where the assertion started, it fails with the stack
//!   kept, charging a match call for each frame its scan walked
//!   ([`vlb_failed_at`]); otherwise it ends the lookbehind as
//!   `assert::look_ended` ends a `spec::look_g_at` one.
#[allow(unused_imports)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::vm::spec::GroupNext;
#[cfg(verus_keep_ghost)]
use crate::vm::spec::snap_of;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

/// The frames a `LookEnd`'s scan walks over the stack `s` when the
/// topmost lookaround's open frame is at `i` (`assert::find_open`, with no
/// closed frame above it): every frame above it but a look frame.
pub(crate) open spec fn walked_at(s: Seq<Frame>, i: int) -> nat {
    crate::vm::spec_vlb::walked_f(s, i + 1, s.len() as int)
}

/// What a `LookEnd` at `a.pc` does from `a` when the topmost lookaround's
/// open frame `i` (`assert::top_group`) is that of a
/// `spec_vlb::look_v_at` lookbehind it ends, in a `spec_vlb::vlb_prog`
/// program (VS-vlb part 2), as `spec_vlb::vlb_step` says: where the body
/// ended elsewhere than where the assertion started, it fails with the
/// stack and the state kept, charging a match call for each frame its
/// scan walked ([`walked_at`]); otherwise it cuts the stack to below the
/// frame and goes back where the assertion started, as
/// `assert::look_ended` says of a `spec::look_g_at` lookaround.
#[verifier::opaque]
pub(crate) open spec fn vlb_ended<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>) -> bool {
    r is Ok ==> exists|i: int|
        #[trigger] top_group(a.state.stack@, i, true) && match a.state.stack@[i] {
            Frame::Group { pc, pos, trail, .. } => {
                &&& crate::vm::spec_vlb::look_v_at(*a.prog, pc as int)
                &&& crate::vm::spec_vlb::vlb_prog(*a.prog)
                &&& a.prog.insts@[pc as int]->end == a.pc
                &&& if a.pos != pos {
                    &&& r == Ok::<Step, i32>(Step::Fail)
                    &&& look1_kept(a, b)
                    &&& b.within(a, 1 + walked_at(a.state.stack@, i) as int)
                } else {
                    &&& group_kept(a, b)
                    &&& b.same_ext(a)
                    &&& b.pc == a.pc
                    &&& b.pos == pos
                    &&& b.state.stack@ == a.state.stack@.subrange(0, i)
                    &&& b.step_charged(a)
                    &&& if a.prog.insts@[pc as int]->look.negated {
                        &&& r == Ok::<Step, i32>(Step::Fail)
                        &&& same_state(b.config(), undo_spec(a.config(), a.state.trail@, trail as int))
                        &&& b.state.trail@ == if i == 0 {
                            Seq::<Undo>::empty()
                        } else {
                            cut_trail(a.state.trail@, trail as int)
                        }
                    } else {
                        &&& r == Ok::<Step, i32>(Step::Goto((a.pc + 1) as usize))
                        &&& same_state(b.config(), a.config())
                        &&& b.state.trail@ == if i == 0 {
                            Seq::<Undo>::empty()
                        } else {
                            a.state.trail@
                        }
                    }
                }
            },
            _ => false,
        }
}

/// The limit a `LookEnd` that [`vlb_ended`] describes may meet charging
/// the frames its scan walked (VS-vlb part 2): the match limit, within
/// [`walked_at`] match calls of `a`'s.
#[verifier::opaque]
pub(crate) open spec fn vlb_hit<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, e: i32) -> bool {
    exists|i: int|
        #[trigger] top_group(a.state.stack@, i, true) && (a.state.stack@[i] matches Frame::Group { pc, pos, .. }
            && crate::vm::spec_vlb::look_v_at(*a.prog, pc as int) && crate::vm::spec_vlb::vlb_prog(*a.prog) && a.pos != pos
            && a.prog.insts@[pc as int]->end == a.pc) && e
            == codes::ERROR_MATCHLIMIT && a.budget.spec_match_limit() <= a.budget.spec_match_calls() + walked_at(
            a.state.stack@,
            i,
        )
}

/// A limit [`vlb_hit`] names is met in a `spec_vlb::vlb_prog` program
/// (VS-vlb part 2).
pub(crate) proof fn lemma_vlb_hit_prog<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, e: i32)
    requires
        vlb_hit(a, e),
    ensures
        crate::vm::spec_vlb::vlb_prog(*a.prog),
        !crate::vm::spec_scs::scs_prog(*a.prog),
{
    reveal(vlb_hit);
    crate::vm::spec_vlb::lemma_vlb_prog(*a.prog);
}

/// A program a variable-length lookbehind's frames are in has no closed
/// frame over the frames `assert::frames_g` names (VS-vlb part 2), so the
/// scan's count is [`walked_at`].
pub(crate) proof fn lemma_vlb_no_closed<U>(prog: Program<U>, s: Seq<Frame>, i: int)
    requires
        0 <= i,
        frames_g(prog, s),
        crate::vm::spec_vlb::vlb_prog(prog),
    ensures
        forall|j: int| i < j < s.len() ==> !closed_look(#[trigger] s[j]),
        !crate::vm::spec_napl::napl_prog(prog),
        !crate::vm::spec_scs::scs_prog(prog),
{
    crate::vm::spec_vlb::lemma_vlb_prog(prog);
    lemma_frames_g_no_closed(prog, s);
    reveal(crate::vm::spec_napl::no_closed_frames);
}

/// A program a variable-length lookbehind's frames are in has no
/// scan-substring restore frame over the frames `assert::frames_g` names
/// (VS-scs): it is no `spec_scs::scs_prog` program.
pub(crate) proof fn lemma_vlb_no_rs_frames<U>(prog: Program<U>, s: Seq<Frame>)
    requires
        frames_g(prog, s),
        crate::vm::spec_vlb::vlb_prog(prog),
    ensures
        forall|j: int|
            0 <= j < s.len() ==> !(#[trigger] s[j] matches Frame::Group { kind: GroupKind::Look, aux, .. } && scs_frame(aux)),
{
    crate::vm::spec_vlb::lemma_vlb_prog(prog);
    reveal(frames_g);
    assert forall|j: int| 0 <= j < s.len() implies !(#[trigger] s[j] matches Frame::Group { kind: GroupKind::Look, aux, .. }
        && scs_frame(aux)) by {
        if let Frame::Group { kind: GroupKind::Look, pc, aux, .. } = s[j] {
            if scs_frame(aux) {
                assert(!crate::vm::spec_scs::scs_frame_ok(prog, pc as int, aux));
                assert(!crate::vm::spec_napl::napl_frame(prog, pc as int, aux));
                assert(!crate::vm::spec_vlb::vlb_frame(prog, pc as int, aux));
            }
        }
    }
}

/// [`look_end`]'s exit for a variable-length lookbehind whose body ended
/// elsewhere than where it started (VS-vlb part 2): from `a`, the stack
/// and the state kept, `b` charged the `w` frames its scan walked.
pub(crate) proof fn lemma_vlb_failed<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, i: int, w: int)
    requires
        top_group(a.state.stack@, i, true),
        a.state.stack@[i] matches Frame::Group { pc, pos, .. } && crate::vm::spec_vlb::look_v_at(*a.prog, pc as int)
            && crate::vm::spec_vlb::vlb_prog(*a.prog) && a.prog.insts@[pc as int]->end == a.pc && a.pos != pos,
        w == walked_at(a.state.stack@, i),
        b.prog == a.prog && b.budget.same_limits(a.budget) && b.kept_limits(a) && b.state.stack@ == a.state.stack@
            && b.pc == a.pc && b.pushed == a.pushed && b.input == a.input && b.pos == a.pos,
        b.state.open_look == a.state.open_look && b.state.trail@ == a.state.trail@,
        b.kept_window(a),
        b.budget.spec_match_calls() == a.budget.spec_match_calls() + w,
        *b.state == *a.state && b.in_scs == a.in_scs,
    ensures
        vlb_ended(a, b, Ok::<Step, i32>(Step::Fail)),
{
    reveal(vlb_ended);
    reveal(Machine::snaps_kept);
    assert(b.config() == a.config()) by {
        assert(b.config().regs =~= a.config().regs);
        assert(b.config().slots =~= a.config().slots);
    }
    assert(b.core_need() == a.core_need());
    assert(look1_kept(a, b));
    assert(top_group(a.state.stack@, i, true));
}

/// `a`'s match limit is within `w` more match calls (VS-vlb part 2).
pub(crate) open spec fn vlb_lim<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, w: int) -> bool {
    a.budget.spec_match_limit() <= a.budget.spec_match_calls() + w
}

/// What [`look_end`] knows of the topmost lookaround's open frame `i`, at
/// `pc`, before it ends a variable-length one (VS-vlb part 2): over the
/// frames `assert::frames_g` names (`gg`), a lookbehind of more than one
/// length is a `spec_vlb::look_v_at` one in a `spec_vlb::vlb_prog`
/// program, the frames its scan walked, `w`, are [`walked_at`], and the
/// match limit within `w` calls is [`vlb_hit`].
pub(crate) proof fn lemma_vlb_end_pre<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, i: int, w: int, pc: int, variable: bool, gg: bool)
    requires
        gg ==> frames_g(*a.prog, a.state.stack@) && top_group(a.state.stack@, i, true),
        0 <= i < a.state.stack@.len(),
        a.state.stack@[i] matches Frame::Group { pc: p, .. } && p as int == pc,
        frames_g(*a.prog, a.state.stack@) && !crate::vm::spec_scs::nc_prog(*a.prog) ==> ((forall|j: int|
            i < j < a.state.stack@.len() ==> !closed_look(#[trigger] a.state.stack@[j])) ==> w == walked_at(a.state.stack@, i)),
        variable ==> (0 <= pc < a.prog.insts@.len() && (a.prog.insts@[pc] matches Inst::LookStart { look, .. } && (look.kind matches LookKind::Behind {
            min,
            max,
        } && min != max))),
    ensures
        gg && variable ==> crate::vm::spec_vlb::look_v_at(*a.prog, pc) && crate::vm::spec_vlb::vlb_prog(*a.prog) && w == walked_at(
            a.stack_seq(),
            i,
        ) && (a.pos != a.stack_seq()[i]->Group_pos && a.prog.insts@[pc]->end == a.pc ==> vlb_lim(a, w) ==> vlb_hit(a, codes::ERROR_MATCHLIMIT)),
{
    if gg && variable {
        let prog = *a.prog;
        let s = a.state.stack@;
        lemma_frames_g_top(prog, s, i);
        reveal(gc_top);
        if crate::vm::spec_napl::napl_prog(prog) {
            reveal(n_top);
            crate::vm::spec_napl::lemma_look_n_apart(prog, pc);
            assert(false);
        }
        if crate::vm::spec_scs::scs_prog(prog) {
            // VS-scs: a scan_substring's frame is no lookbehind's (#2108:
            // nor is a group lookaround's of one length).
            if super::scs::s_top(prog, pc) {
                super::scs::lemma_s_top(prog, pc);
            }
            assert(false);
        }
        assert(crate::vm::spec_vlb::look_v_at(prog, pc) && crate::vm::spec_vlb::vlb_prog(prog));
        lemma_vlb_no_closed(prog, s, i);
        assert(w == walked_at(s, i));
        reveal(vlb_hit);
        assert(top_group(s, i, true));
    }
}

/// [`look_end`]'s steps for a variable-length lookbehind whose body ended
/// where it started (VS-vlb part 2), as `assert::lemma_look_ended` says
/// of a `spec::look_g_at` lookaround: from `a`, `d` once its body's
/// writes are undone (negative) or kept (positive), `n` once the end is
/// recorded as inspected, and `b` with the stack cut to below its frame
/// `i` and back where it was entered, going on to `target`.
pub(crate) proof fn lemma_vlb_closed<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    d: &Machine<'a, 's, U>,
    n: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    i: int,
    target: Option<usize>,
    pc: u32,
    pos: usize,
    trail: usize,
)
    requires
        top_group(a.state.stack@, i, true),
        a.state.stack@[i] matches Frame::Group { pc: p, pos: q, trail: t, .. } && p == pc && q == pos && t == trail,
        crate::vm::spec_vlb::look_v_at(*a.prog, pc as int),
        crate::vm::spec_vlb::vlb_prog(*a.prog),
        a.prog.insts@[pc as int] matches Inst::LookStart { end, .. } && end == a.pc,
        a.pos == pos,
        b.pos == pos,
        a.prog.insts@[pc as int]->look.negated ==> discarded_g(a, d, trail as int) && d.state.stack@ == a.state.stack@.subrange(
            0,
            i,
        ) && *d.budget == *a.budget && d.pushed == a.pushed && d.pc == a.pc,
        !a.prog.insts@[pc as int]->look.negated ==> *d == *a,
        target == if a.prog.insts@[pc as int]->look.negated {
            None
        } else {
            Some((a.pc + 1) as usize)
        },
        n.state.stack@ == d.state.stack@ && n.state.trail@ == d.state.trail@ && n.state.regs@ == d.state.regs@
            && n.state.slots@ == d.state.slots@ && n.state.start == d.state.start && *n.budget == *d.budget && n.pushed
            == d.pushed && n.pc == d.pc && group_kept(d, n) && n.core_need() == d.core_need() && n.same_vecs_core(d),
        b.state.stack@ == n.state.stack@.subrange(0, i) && b.pc == n.pc && *b.budget == *n.budget && b.pushed == n.pushed
            && closed_g(n, b),
    ensures
        vlb_ended(
            a,
            b,
            Ok::<Step, i32>(
                match target {
                    Some(t) => Step::Goto(t),
                    None => Step::Fail,
                },
            ),
        ),
{
    lemma_top_group(a.state.stack@, i, true);
    reveal(vlb_ended);
    reveal(Machine::undone);
    reveal(discarded_g);
    reveal(closed_g);
    let s = a.state.stack@;
    assert(b.state.stack@ =~= s.subrange(0, i));
    assert(b.config().regs =~= n.config().regs);
    assert(b.config().slots =~= n.config().slots);
    assert(n.config().regs =~= d.config().regs);
    assert(n.config().slots =~= d.config().slots);
    assert(top_group(s, i, true));
}

/// In a program with no `spec_vlb::look_v_at` lookbehind (VS-vlb part 2:
/// one `spec::specified_cv` admits, until it admits them), no `LookEnd`
/// ends one: neither [`vlb_ended`] nor [`vlb_hit`] holds.
pub(crate) proof fn lemma_vlb_none<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>, e: i32)
    requires
        crate::vm::spec_vlb::no_vlb(*a.prog),
    ensures
        r is Ok ==> !vlb_ended(a, b, r),
        !vlb_hit(a, e),
{
    reveal(vlb_ended);
    reveal(vlb_hit);
    if crate::vm::spec_vlb::vlb_prog(*a.prog) {
        crate::vm::spec_vlb::lemma_vlb_prog(*a.prog);
    }
}

/// What the `LookStart` at `a.pc` of a `spec_vlb::look_v_at` lookbehind
/// does from `a` (VS-vlb part 2), as `spec_vlb::vlb_step` says, for its
/// two steps' fuel (`spec_vlb::vlb_cost`): with fewer characters above the
/// floor than its shortest length, the body cannot match, decided at once
/// with the state kept (a negative one goes on past its `LookEnd`, a
/// positive one fails); otherwise it opens the lookbehind
/// (`assert::look_opened`) and, with a shorter length left, pushes the
/// retry frame right above its open frame, within two steps' worth, and
/// goes on into its body at the longest length's start. Over frames whose
/// marks are in order the state model reads the stack as `a`'s with the
/// lookbehind's mark and the retry choice point (`spec_vlb::push_retry`)
/// pushed. A limit error is one two steps account for. Opaque, so that
/// the other steps' proofs do not carry it.
#[verifier::opaque]
pub(crate) open spec fn vlb_started<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>) -> bool {
    let pc = a.pc as int;
    let (start, chars) = crate::vm::spec_vlbu::vlb_walk(*a.prog, view_c(a), a.config(), crate::vm::spec_vlb::behind_max(*a.prog, pc));
    let min = crate::vm::spec_vlb::behind_min(*a.prog, pc);
    &&& r matches Err(e) ==> (limit_code(e) ==> a.over(e, 1))
    &&& r is Ok ==> if chars < min {
        &&& b.step_charged_np(a)
        &&& look1_kept(a, b)
        &&& r == Ok::<Step, i32>(
            if a.prog.insts@[pc]->look.negated {
                Step::Goto((a.prog.insts@[pc]->end + 1) as usize)
            } else {
                Step::Fail
            },
        )
    } else {
        &&& r == Ok::<Step, i32>(Step::Next)
        &&& b.within(a, 2)
        &&& group_kept(a, b)
        &&& b.same_ext(a)
        &&& b.pc == a.pc
        &&& b.pos == start
        &&& b.config() == moved(a.config(), pc, b.pos as int)
        &&& marks_sorted(a.state.stack@, a.state.trail@.len() as int) ==> {
            &&& snaps(b.state.stack@, b.state.trail@, b.config()) == crate::vm::spec_vlb::push_retry(
                snaps(a.state.stack@, a.state.trail@, a.config()).push(
                    crate::vm::spec::ChoiceC::Mark(a.config(), crate::vm::spec::MarkKind::Look),
                ),
                a.config(),
                start,
                chars - min,
            )
            &&& marks_sorted(b.state.stack@, b.state.trail@.len() as int)
        }
    }
}

/// A limit error a call from `w`, which charged what `a` did, meets at
/// once is one a step from `a` accounts for (VS-vlb part 2).
pub(crate) proof fn lemma_vlb_hit_over<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, w: &Machine<'a, 's, U>)
    requires
        *w.budget == *a.budget,
        w.state.stack@.len() == a.state.stack@.len(),
        w.core_need() == a.core_need(),
    ensures
        forall|e: i32| #[trigger] w.limit_hit(e) ==> a.over(e, 1),
        forall|e: i32| #[trigger] w.push_hit(e) ==> a.over(e, 1),
{
}

/// A push's limit error from `o`, within a step of `a`, is one two steps
/// from `a` account for (VS-vlb part 2).
pub(crate) proof fn lemma_vlb_push_over<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, w: &Machine<'a, 's, U>, o: &Machine<'a, 's, U>)
    requires
        o.step_charged(w),
        *w.budget == *a.budget,
        w.state.stack@.len() == a.state.stack@.len(),
        w.core_need() == a.core_need(),
    ensures
        forall|e: i32| #[trigger] o.push_hit(e) ==> a.over(e, 1),
{
    let k = vstd::layout::size_of::<Frame>() + 2 * vstd::layout::size_of::<Undo>();
    assert(vstd::layout::size_of::<Frame>() <= k);
}

/// [`look_behind`]'s variable-length lookbehind with room for its
/// shortest length (VS-vlb part 2), as [`vlb_started`] says: `w` is `a`
/// with the walk back recorded, `o` it with the open frame pushed, `p` it
/// with the retry frame pushed when a shorter length is left (`left > 0`),
/// and `b` it moved back to `start`.
#[verifier::spinoff_prover]
pub(crate) proof fn lemma_vlb_open<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    w: &Machine<'a, 's, U>,
    o: &Machine<'a, 's, U>,
    p: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    chars: int,
    start: int,
)
    requires
        crate::vm::spec_vlb::look_v_at(*a.prog, a.pc as int),
        (start, chars) == crate::vm::spec_vlbu::vlb_walk(*a.prog, view_c(a), a.config(), crate::vm::spec_vlb::behind_max(*a.prog, a.pc as int)),
        chars >= crate::vm::spec_vlb::behind_min(*a.prog, a.pc as int),
        chars - crate::vm::spec_vlb::behind_min(*a.prog, a.pc as int) + RETRY <= usize::MAX,
        look_opened(w, o, a.pc as int, a.pos as int),
        o.pos == w.pos,
        o.step_charged(w),
        *w.state == *a.state && w.pc == a.pc && w.pos == a.pos && *w.budget == *a.budget && w.pushed == a.pushed,
        group_kept(a, w),
        w.same_ext(a),
        ({
            let left = chars - crate::vm::spec_vlb::behind_min(*a.prog, a.pc as int);
            &&& left > 0 ==> p.state.stack@ == o.state.stack@.push(
                Frame::Group {
                    kind: GroupKind::Look,
                    pc: a.pc as u32,
                    pos: start as usize,
                    trail: o.state.trail@.len() as usize,
                    aux: (RETRY + left) as usize,
                },
            ) && p.push_charged(o, Ok::<(), i32>(())) && p.state_kept(o) && group_kept(o, p) && p.same_ext(o) && p.pos == o.pos
                && p.pc == o.pc && p.state.trail@ == o.state.trail@
            &&& left <= 0 ==> *p == *o
        }),
        *b.state == *p.state && b.pc == p.pc && *b.budget == *p.budget && b.pushed == p.pushed,
        group_kept(p, b),
        b.same_ext(p),
        b.pos == start,
    ensures
        vlb_started(a, b, Ok::<Step, i32>(Step::Next)),
{
    reveal(vlb_started);
    reveal(look_opened);
    let pc = a.pc as int;
    let min = crate::vm::spec_vlb::behind_min(*a.prog, pc);
    let left = chars - min;
    assert(w.config() == a.config()) by {
        assert(w.config().regs =~= a.config().regs);
        assert(w.config().slots =~= a.config().slots);
    }
    assert(a.config() == moved(a.config(), pc, a.pos as int));
    assert(o.config() == a.config());
    assert(p.config() == a.config()) by {
        assert(p.config().regs =~= o.config().regs);
        assert(p.config().slots =~= o.config().slots);
    }
    assert(b.config() == moved(a.config(), pc, b.pos as int)) by {
        assert(b.config().regs =~= p.config().regs);
        assert(b.config().slots =~= p.config().slots);
    }
    assert(w.core_need() == a.core_need());
    assert(b.core_need() == p.core_need());
    if marks_sorted(a.state.stack@, a.state.trail@.len() as int) {
        assert(w.state.stack@ == a.state.stack@ && w.state.trail@ == a.state.trail@);
        let mk = crate::vm::spec::ChoiceC::Mark(a.config(), crate::vm::spec::MarkKind::Look);
        assert(snaps(o.state.stack@, o.state.trail@, o.config()) == snaps(a.state.stack@, a.state.trail@, a.config()).push(mk));
        if left > 0 {
            let f = Frame::Group {
                kind: GroupKind::Look,
                pc: a.pc as u32,
                pos: start as usize,
                trail: o.state.trail@.len() as usize,
                aux: (RETRY + left) as usize,
            };
            vstd::std_specs::vec::axiom_spec_len(&o.state.trail);
            assert(snap_mark(f) == Some(o.state.trail@.len() as int));
            lemma_snaps_push(o.state.stack@, o.state.trail@, o.config(), f);
            assert(lift_frame(f, o.config()) == crate::vm::spec_vlb::retry_c(a.config(), start, left));
        }
        lemma_snaps_state(b.state.stack@, b.state.trail@, b.config(), p.config());
    }
}

/// [`look_behind`]'s variable-length lookbehind too near the floor (VS-vlb
/// part 2), as [`vlb_started`] says: the verdict of a failed body, at
/// once, with the state kept, `t` as `verdict` gives it.
pub(crate) proof fn lemma_vlb_short<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, t: Option<usize>, chars: int)
    requires
        crate::vm::spec_vlb::look_v_at(*a.prog, a.pc as int),
        chars == crate::vm::spec_vlbu::vlb_walk(*a.prog, view_c(a), a.config(), crate::vm::spec_vlb::behind_max(*a.prog, a.pc as int)).1,
        chars < crate::vm::spec_vlb::behind_min(*a.prog, a.pc as int),
        b.step_charged_np(a),
        look1_kept(a, b),
        t == if a.prog.insts@[a.pc as int]->look.negated {
            Some((a.prog.insts@[a.pc as int]->end + 1) as usize)
        } else {
            None::<usize>
        },
    ensures
        vlb_started(
            a,
            b,
            Ok::<Step, i32>(
                match t {
                    Some(x) => Step::Goto(x),
                    None => Step::Fail,
                },
            ),
        ),
{
    reveal(vlb_started);
}

/// The state model's retry from `a` (VS-vlb part 2), as [`retried`]
/// reads it, goes on into the body (`spec_vlb::retry_step`'s `Go`): where
/// `assert::retry`'s push of the next retry frame may meet a limit.
/// Opaque, as [`retried`] is.
#[verifier::opaque]
pub(crate) open spec fn retry_go<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, pc: int, start: int, left: int) -> bool {
    marks_sorted(a.state.stack@, a.state.trail@.len() as int) ==> crate::vm::spec_vlb::retry_step(
        *a.prog,
        view_c(a),
        moved(a.config(), -2 - pc, start),
        left,
        snaps(a.state.stack@, a.state.trail@, a.config()),
    ) is Go
}

/// What [`backtrack`] does onto a retry frame (VS-vlb part 2), `a` with
/// the frame popped and the trail undone to its mark, for the lookbehind
/// at `pc` whose try started at `start` with `left` shorter lengths
/// left, as `spec_vlb::retry_step` says from the retry choice point
/// (`spec_vlb::retry_c`) over `a`'s stack: no next try goes on
/// backtracking as it is; the next one, a character later, resumes in the
/// body with the next retry frame pushed while a length is left after
/// it, a push's worth, and over frames whose marks are in order the state
/// model reads the stack as the step's. A limit error is the push's.
/// Opaque, so that [`backtrack`]'s other paths do not carry it.
#[verifier::opaque]
pub(crate) open spec fn retried<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    r: Result<Backtrack, i32>,
    pc: int,
    start: int,
    left: int,
) -> bool {
    let below = snaps(a.state.stack@, a.state.trail@, a.config());
    let x = moved(a.config(), -2 - pc, start);
    &&& r matches Err(e) ==> (limit_code(e) ==> a.push_hit(e))
    &&& r is Ok && marks_sorted(a.state.stack@, a.state.trail@.len() as int) ==> match crate::vm::spec_vlb::retry_step(
        *a.prog,
        view_c(a),
        x,
        left,
        below,
    ) {
        GroupNext::Back(_) => r == Ok::<Backtrack, i32>(Backtrack::Continue) && *b == *a,
        GroupNext::Go(n, st) => {
            &&& r == Ok::<Backtrack, i32>(Backtrack::Resume)
            &&& b.config() == n
            &&& group_kept(a, b)
            &&& b.same_ext(a)
            &&& b.budget.same_limits(a.budget)
            &&& b.budget.spec_match_calls() <= a.budget.spec_match_calls() + 1
            &&& b.state.stack@.len() <= a.state.stack@.len() + 1
            &&& b.core_need() <= a.core_need() + vstd::layout::size_of::<Frame>()
            &&& snaps(b.state.stack@, b.state.trail@, b.config()) == st
            &&& marks_sorted(b.state.stack@, b.state.trail@.len() as int)
        },
        GroupNext::Stuck => false,
    }
}

/// [`retry`]'s next try (VS-vlb part 2), as [`retried`] says: from `a`,
/// `p` with the next retry frame pushed when `left > 1` (else `a`), and
/// `b` moved to `pc + 1` at `next`.
pub(crate) proof fn lemma_retried_go<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    p: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    pc: int,
    start: int,
    left: int,
    next: int,
    orig: int,
)
    requires
        0 <= pc <= u32::MAX,
        a.state.stack@.len() > 0,
        a.state.stack@.last() matches Frame::Group { kind: GroupKind::Look, pos, aux, .. } && aux == OPEN && pos == orig,
        0 <= start < a.input.subject@.len(),
        next == crate::vm::spec_vlbu::vlb_next(*a.prog, view_c(a), start),
        view_c(a).s == a.input.subject@,
        left > 0 && next <= orig,
        left + RETRY <= usize::MAX,
        left > 1 ==> p.state.stack@ == a.state.stack@.push(
            Frame::Group { kind: GroupKind::Look, pc: pc as u32, pos: next as usize, trail: a.state.trail@.len() as usize, aux: (RETRY + (left - 1)) as usize },
        ) && p.push_charged(a, Ok::<(), i32>(())) && p.state_kept(a) && group_kept(a, p) && p.same_ext(a) && p.state.trail@ == a.state.trail@ && p.pc == a.pc
            && p.pos == a.pos,
        left <= 1 ==> *p == *a,
        *b.state == *p.state && *b.budget == *p.budget && b.pushed == p.pushed && group_kept(p, b) && b.same_ext(p),
        b.pc == pc + 1,
        b.pos == next,
    ensures
        retried(a, b, Ok::<Backtrack, i32>(Backtrack::Resume), pc, start, left),
{
    reveal(retried);
    reveal(crate::vm::spec_vlb::retry_step);
    let below = snaps(a.state.stack@, a.state.trail@, a.config());
    let x = moved(a.config(), -2 - pc, start);
    let n = below.len() - 1;
    assert(a.state.stack@.last() == a.state.stack@[n]);
    if marks_sorted(a.state.stack@, a.state.trail@.len() as int) {
        crate::vm::spec::lemma_snaps_pop(a.state.stack@, a.state.trail@, a.config());
    }
    assert(p.config() == a.config()) by {
        assert(p.config().regs =~= a.config().regs);
        assert(p.config().slots =~= a.config().slots);
    }
    assert(b.config() == moved(a.config(), pc + 1, next)) by {
        assert(b.config().regs =~= p.config().regs);
        assert(b.config().slots =~= p.config().slots);
    }
    assert(moved(x, -1 - x.pc, next) == moved(a.config(), pc + 1, next));
    assert(moved(x, -2 - x.pc, x.pos) == moved(a.config(), pc, start));
    if marks_sorted(a.state.stack@, a.state.trail@.len() as int) {
        if left > 1 {
            vstd::std_specs::vec::axiom_spec_len(&a.state.trail);
            let f = Frame::Group {
                kind: GroupKind::Look,
                pc: pc as u32,
                pos: next as usize,
                trail: a.state.trail@.len() as usize,
                aux: (RETRY + (left - 1)) as usize,
            };
            vstd::std_specs::vec::axiom_spec_len(&a.state.trail);
            assert(snap_mark(f) == Some(a.state.trail@.len() as int));
            lemma_snaps_push(a.state.stack@, a.state.trail@, a.config(), f);
            assert(lift_frame(f, a.config()) == crate::vm::spec_vlb::retry_c(moved(a.config(), pc, start), next, left - 1));
        }
        lemma_snaps_state(b.state.stack@, b.state.trail@, b.config(), p.config());
    }
}

/// [`backtrack`]'s retry frame as [`retried`] says, outside UTF mode
/// (VS-vlb part 2). Opaque, so that the callers that pop other frames
/// (`verbs::unwind`) do not carry it.
#[verifier::opaque]
pub(crate) open spec fn retry_backed<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Backtrack, i32>, f: Frame) -> bool {
    f matches Frame::Group { kind: GroupKind::Look, aux, .. } && aux >= RETRY ==> (retried(
        a,
        b,
        r,
        f->Group_pc as int,
        f->Group_pos as int,
        f->Group_aux - RETRY,
    ) && (r matches Err(e) ==> (limit_code(e) ==> a.push_hit(e) && retry_go(a, f->Group_pc as int, f->Group_pos as int, f->Group_aux
        - RETRY))))
}

/// The topmost lookaround's open frame (`spec_napl::fr_top`) is that of a
/// `spec_vlb::look_v_at` lookbehind of a `spec_vlb::vlb_prog` program
/// this `LookEnd` ends, and the body ended elsewhere than where it
/// started (VS-vlb part 2): the `LookEnd` fails, charging the frames its
/// scan walked, a wide step of [`vlb_end_u`]. Opaque, so that the run's
/// prover does not unfold it at every instruction.
#[verifier::opaque]
pub(crate) open spec fn vlb_end_fails<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>) -> bool {
    let s = a.state.stack@;
    let i = crate::vm::spec_napl::fr_top(s, true);
    &&& 0 <= i < s.len()
    &&& s[i] matches Frame::Group { pc, pos, .. } && crate::vm::spec_vlb::look_v_at(*a.prog, pc as int)
        && crate::vm::spec_vlb::vlb_prog(*a.prog) && a.prog.insts@[pc as int]->end == a.pc && a.pos != pos
}

/// [`vlb_end_fails`]'s other half (VS-vlb part 2): the topmost
/// lookaround's open frame is that of a `spec_vlb::look_v_at` lookbehind
/// of a `spec_vlb::vlb_prog` program this `LookEnd` ends, and the body
/// ended where it started: the `LookEnd` cuts to below the frame, a wide
/// step of one step's fuel, so that the run with marks
/// (`spec::vm_run_cm`) need not take it. Opaque, as [`vlb_end_fails`] is.
#[verifier::opaque]
pub(crate) open spec fn vlb_end_cuts<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>) -> bool {
    let s = a.state.stack@;
    let i = crate::vm::spec_napl::fr_top(s, true);
    &&& 0 <= i < s.len()
    &&& s[i] matches Frame::Group { pc, pos, .. } && crate::vm::spec_vlb::look_v_at(*a.prog, pc as int)
        && crate::vm::spec_vlb::vlb_prog(*a.prog) && a.prog.insts@[pc as int]->end == a.pc && a.pos == pos
}

/// A `LookEnd` [`vlb_ended`] describes is one [`vlb_end_fails`] or
/// [`vlb_end_cuts`] names (VS-vlb part 2): its topmost lookaround's frame
/// is `spec_napl::fr_top`'s.
pub(crate) proof fn lemma_vlb_ended_at<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>)
    requires
        vlb_ended(a, b, r),
        r is Ok,
    ensures
        vlb_end_fails(a) || vlb_end_cuts(a),
{
    reveal(vlb_ended);
    reveal(vlb_end_fails);
    reveal(vlb_end_cuts);
    reveal(top_group);
    let s = a.state.stack@;
    let i = choose|i: int|
        #[trigger] top_group(s, i, true) && match s[i] {
            Frame::Group { pc, .. } => crate::vm::spec_vlb::look_v_at(*a.prog, pc as int) && crate::vm::spec_vlb::vlb_prog(*a.prog)
                && a.prog.insts@[pc as int]->end == a.pc,
            _ => false,
        };
    assert(crate::vm::spec_napl::fr_top(s, true) == i);
}

/// The fuel a failing `LookEnd` ([`vlb_end_fails`]) takes (VS-vlb part
/// 2): a step's, and a match call's for each frame its scan walked
/// ([`walked_at`]).
pub(crate) open spec fn vlb_end_u<'a, 's, U: CodeUnit>(a: &Machine<'a, 's, U>) -> nat {
    1 + walked_at(a.state.stack@, crate::vm::spec_napl::fr_top(a.state.stack@, true))
}

} // verus!
