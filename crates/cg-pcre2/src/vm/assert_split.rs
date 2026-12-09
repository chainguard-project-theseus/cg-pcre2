//! VS-napl's split of [`look_end`]'s atomic exit and [`look_behind`]'s two
//! exits into exec functions on provers of their own (#1796):
//! [`close_atomic`], [`behind_short`] and [`behind_open`], and (#1825)
//! `look_end`'s non-atomic exit, [`close_non_atomic`]. A child module
//! of `assert`, so that they call its private steps and lemmas as they
//! are.
#[allow(unused_imports)]
use super::*;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

/// [`look_end`]'s exit for an atomic assertion, or one `(*ACCEPT)` ends:
/// from `a` (the machine at the `LookEnd`), `d` once its body's writes were
/// discarded or put back, and `u` before the end was recorded as
/// inspected, it cuts the stack to below the open frame `i` and goes back
/// where the assertion started, as [`look_end`] ensures. An exec function of
/// its own (VS-napl), so that `look_end`'s prover takes the steps' contracts
/// as they are.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
pub(super) fn close_atomic<'a, 's, U: CodeUnit>(
    m: &mut Machine<'a, 's, U>,
    asr: &Assertion,
    i: usize,
    orig: usize,
    outer: Option<Option<usize>>,
    Ghost(accept): Ghost<bool>,
    Ghost(a): Ghost<Machine<'a, 's, U>>,
    Ghost(d): Ghost<Machine<'a, 's, U>>,
    Ghost(u): Ghost<Machine<'a, 's, U>>,
    Ghost(pc): Ghost<u32>,
    Ghost(trail): Ghost<usize>,
    Ghost(gg): Ghost<bool>,
) -> (r: Result<Step, i32>)
    requires
        // The machine at the `LookEnd`.
        a.window(),
        a.cur_wt(),
        (a.pc as int) < a.prog.insts@.len(),
        if accept {
            is_accept(a.prog.insts@[a.pc as int])
        } else {
            a.prog.insts@[a.pc as int] is LookEnd
        },
        // VS-napl-acc: `(*ACCEPT)` in a non-atomic body too.
        gg == (frames_g(*a.prog, a.stack_seq()) && (a.covered() || !crate::vm::spec_scs::nc_prog(*a.prog))),
        gg ==> top_group(a.stack_seq(), i as int, true),
        // Its open frame (`opened`, `lemma_look_end_wt`).
        i < a.stack_seq().len() && open_look(a.stack_seq()[i as int]),
        a.covered() ==> a.looks() == alpha(a.stack_seq().subrange(0, i as int)).push(opener(a.stack_seq()[i as int])) && inl(
            a.prog,
            a.stack_seq(),
        ) == inl(a.prog, a.stack_seq().subrange(0, i + 1)),
        a.state.stack@[i as int] matches Frame::Group { pc: p, pos: o, trail: t, .. } && p == pc && o == orig && t == trail,
        crate::vm::exec::frame_at_floor(a.prog, a.stack_seq()[i as int], a.floor, a.whole@.len() as int, a.attempt_end()),
        a.covered() ==> crate::vm::witness::rewind(a.state.open_look, a.state.trail@, mark(a.state.stack@[i as int])) == inl(
            a.prog,
            a.state.stack@.subrange(0, i as int),
        ) && frame_wt(a.prog, a.whole@, a.input.at as int, a.state.stack@[i as int], alpha(a.state.stack@.subrange(0, i as int)))
            && 0 <= pc < a.prog.insts@.len() && plain_look(a.prog.insts@[pc as int]) && alpha(a.state.stack@) == alpha(
            a.state.stack@.subrange(0, i as int),
        ).push((pc as int, orig as int)) && alpha(a.state.stack@).drop_last() =~= alpha(a.state.stack@.subrange(0, i as int)),
        mark(a.state.stack@[i as int]) == trail,
        // Its assertion.
        (pc as int) < a.prog.insts@.len() && is_assertion(*asr, a.prog.insts@[pc as int]),
        !accept ==> asr.end == a.pc,
        asr.look.atomic || asr.look.negated || asr.cond_no is Some || accept,
        (asr.look.atomic || asr.look.negated || asr.cond_no is Some) == (outer is None),
        // Its body's writes discarded (`discard`) or put back (`put_back`).
        asr.look.negated && !(asr.cond_no is Some) ==> {
            &&& d.prog == a.prog && *d.budget == *a.budget && d.pushed == a.pushed && d.pc == a.pc && d.input == a.input && d.pos
                == a.pos && d.frames() <= a.frames()
            &&& d.state.stack@ == if asr.look.kind is ScanSubstring {
                a.state.stack@
            } else {
                a.state.stack@.subrange(0, i as int)
            }
            &&& d.kept_limits(&a)
            &&& (!(asr.look.kind is ScanSubstring) && !crate::vm::exec::uncharged(a.state.stack@[i as int]) ==> d.measure()
                < a.measure())
            &&& d.kept_window(&a) && d.heap_kept(&a)
            &&& (a.covered() ==> d.state.stack@ == a.state.stack@.subrange(0, i as int) && d.state.open_look == inl(
                a.prog,
                a.state.stack@.subrange(0, i as int),
            ))
            &&& (!(asr.look.kind is ScanSubstring) ==> discarded_g(&a, &d, trail as int))
        },
        !(asr.look.negated && !(asr.cond_no is Some)) ==> {
            &&& d.same_run(&a)
            &&& trail + 1 < a.state.trail@.len() && a.state.trail@[trail as int] is Start && a.state.trail@[trail + 1] is Mark
            &&& a.state.trail@.len() <= d.state.trail@.len() && d.state.trail@.subrange(0, a.state.trail@.len() as int)
                == a.state.trail@
            &&& (!(asr.cond_no is Some || accept) && !(asr.cond_no is Some && accept) ==> d == a)
            &&& ((asr.cond_no is Some || accept) ==> start_put(&a, &d, trail as int, asr.cond_no is Some && accept))
        },
        // A `(*scan_substring:)`'s subject put back (`restore_subject`).
        asr.look.kind is ScanSubstring ==> u.same_run(&d) && u.state.trail@ == d.state.trail@ && u.pos == d.pos,
        !(asr.look.kind is ScanSubstring) ==> u == d,
        u.covered() ==> match outer {
            Some(o) => o == inl(u.prog, a.state.stack@.subrange(0, i as int)),
            None => u.state.open_look == inl(u.prog, a.state.stack@.subrange(0, i as int)),
        },
        // The end recorded as inspected (`Machine::note_used`).
        old(m).last_used == u.last_used,
        old(m).kept_cfg(&u),
        old(m).start_used == u.start_used,
        old(m).heap_same(&u),
        old(m).same_run(&u),
        old(m).input == u.input,
        old(m).pos == u.pos,
        old(m).same_vecs(&u),
        old(m).window(),
        old(m).above_floor(orig),
        i <= old(m).state.stack@.len(),
        // VS-vlb part 2: a variable-length lookbehind ends here where it
        // started (`look_end` failed it otherwise).
        !accept && (asr.look.kind matches LookKind::Behind { min, max } && min != max) ==> a.pos == orig,
    ensures
        r is Ok ==> final(m).step_from(&a),
        r matches Ok(s) ==> final(m).step_wt(&a, a.prog.insts@[a.pc as int], s),
        gg && !accept ==> look_end_g(&a, final(m), r),
        gg && accept && r is Ok ==> accept_ended(&a, final(m), r),
        gg && accept ==> err_g(&a, r),
{
    proof {
        reveal(look_end_g);
        reveal(err_g);
        reveal(Machine::step_wt);
    }
    let ghost mn = *m;
    let ghost s0 = a.state.stack@;
    let ghost sg = a.looks();
    let ghost start = pc as usize;
    proof {
        // The lookarounds the state model runs as groups are atomic, so no
        // outer one is put back and the cut meets no limit.
        if gg {
            lemma_frames_g_top(*a.prog, s0, i as int);
            reveal(gc_top);
            if n_top(*a.prog, pc as int) {
                lemma_n_top(*a.prog, pc as int);
            }
            // VS-scs: no scan_substring's: it is neither atomic nor
            // negative, and no program with `(*ACCEPT)` has one.
            if scs::s_top(*a.prog, pc as int) {
                scs::lemma_s_top(*a.prog, pc as int);
                if accept {
                    crate::vm::spec_scs::lemma_scs_not_at(*a.prog, a.pc as int);
                }
            }
            // VS-napl-acc: but a non-atomic lookaround's, which only
            // `(*ACCEPT)` ends here, puts its outer one back, a trailed
            // write that a limit error accounts for.
            assert(!n_top(*a.prog, pc as int) ==> outer is None);
            if n_top(*a.prog, pc as int) {
                reveal(start_put);
                reveal(hit_g);
                assert(asr.cond_no is None);
                assert(mn.core_need() <= a.core_need() + vstd::layout::size_of::<Undo>());
                assert(*mn.budget == *a.budget);
            }
        }
    }
    let target = close(m, asr, i, orig, outer)?;
    proof {
        if m.covered() {
            lemma_sub_sub(s0, i as int);
            assert(m.state.stack@ == s0.subrange(0, i as int));
            assert(sg.last() == (start as int, orig as int));
            if let Some(t) = target {
                // The pop move of `A'`: back where the lookaround started,
                // with it closed.
                assert(sg == a.looks());
                assert(m.looks() == sg.drop_last());
                assert(edge2(a.prog, a.whole@, a.pc as int, a.pos as int, sg, t as int, m.pos as int, m.looks()));
            }
            assert(m.settled());
        }
        if gg {
            reveal(gc_top);
            if accept {
                // VS-accept-b.
                // VS-vlb part 2: no variable-length lookbehind is in a program
                // with an `(*ACCEPT)`.
                crate::vm::spec_vlb::lemma_vlb_no_verb(*a.prog, a.pc as int);
                // VS-napl-acc: an unnamed one in a program with a non-atomic
                // lookaround ends a non-atomic lookaround, with no closed
                // frame above its open frame (the run invariant).
                reveal(n_top);
                if crate::vm::spec_napl::napl_prog(*a.prog) && crate::vm::spec::accept_at(*a.prog, a.pc as int) {
                    crate::vm::spec_napl::lemma_accept_n_above(&a, i as int);
                }
                if n_top(*a.prog, pc as int) {
                    // VS-napl-acc: a non-atomic lookaround's, its outer
                    // one put back.
                    lemma_n_top(*a.prog, pc as int);
                    assert(target == Some((a.prog.insts@[pc as int]->end + 1) as usize));
                    crate::vm::spec_napl::lemma_accept_n_ended(&a, &d, &mn, &*m, i as int, pc, orig, trail);
                } else {
                    lemma_accept_ended(&a, &d, &mn, &*m, i as int, target, pc, orig, trail, *asr, asr.cond_no is Some);
                }
            } else if look_g_at(*a.prog, pc as int) {
                lemma_look_ended(&a, &d, &mn, &*m, i as int, target, pc, orig, trail);
            } else if crate::vm::spec_vlb::look_v_at(*a.prog, pc as int) && crate::vm::spec_vlb::vlb_prog(*a.prog) {
                // VS-vlb part 2: a variable-length lookbehind, ended where it
                // started.
                vlb::lemma_vlb_closed(&a, &d, &mn, &*m, i as int, target, pc, orig, trail);
            } else {
                // VS-napl: a program with a condition has no closed frame.
                crate::vm::spec_napl::lemma_napl_not_c(*a.prog, pc as int);
                crate::vm::spec_scs::lemma_scs_not_at(*a.prog, pc as int);
                lemma_frames_g_no_closed(*a.prog, s0);
                lemma_cond_ended(&a, &d, &mn, &*m, i as int, target, pc, orig, trail, false);
            }
        }
    }
    Ok(to_step(target))
}

/// [`look_end`]'s exit for a non-atomic lookaround (VS-napl): from `a`
/// (the machine at the `LookEnd`, which putting back the body's writes
/// leaves as it is) and `u` before the end was recorded as inspected, it
/// charges the
/// frames the scan for the open frame `i` walked, closes the frame over
/// the body's choices and goes back where the assertion started, as
/// [`look_end`] ensures. An exec function of its own, as [`close_atomic`]
/// is, so that `look_end`'s prover does not carry these steps' contracts.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
pub(super) fn close_non_atomic<'a, 's, U: CodeUnit>(
    m: &mut Machine<'a, 's, U>,
    asr: &Assertion,
    i: usize,
    orig: usize,
    outer: Option<Option<usize>>,
    start: usize,
    walked: usize,
    scanned_end: usize,
    Ghost(a): Ghost<Machine<'a, 's, U>>,
    Ghost(u): Ghost<Machine<'a, 's, U>>,
    Ghost(pc): Ghost<u32>,
    Ghost(trail): Ghost<usize>,
    Ghost(gg): Ghost<bool>,
) -> (r: Result<Step, i32>)
    requires
        // The machine at the `LookEnd`.
        a.window(),
        a.cur_wt(),
        (a.pc as int) < a.prog.insts@.len(),
        a.prog.insts@[a.pc as int] is LookEnd,
        gg == (frames_g(*a.prog, a.stack_seq()) && (a.covered() || !crate::vm::spec_scs::nc_prog(*a.prog))),
        gg ==> top_group(a.stack_seq(), i as int, true),
        // Every lookaround the state model runs that gets here is
        // non-atomic, found through `open_look` (`opened_n`).
        gg ==> (n_top(*a.prog, pc as int) || scs::s_top(*a.prog, pc as int)) && walked == 0,
        start == pc as usize,
        // Its open frame (`opened`, `lemma_look_end_wt`).
        i < a.stack_seq().len() && open_look(a.stack_seq()[i as int]),
        a.covered() ==> a.looks() == alpha(a.stack_seq().subrange(0, i as int)).push(opener(a.stack_seq()[i as int])) && inl(
            a.prog,
            a.stack_seq(),
        ) == inl(a.prog, a.stack_seq().subrange(0, i + 1)),
        a.state.stack@[i as int] matches Frame::Group { pc: p, pos: o, trail: t, .. } && p == pc && o == orig && t == trail,
        crate::vm::exec::frame_at_floor(a.prog, a.stack_seq()[i as int], a.floor, a.whole@.len() as int, a.attempt_end()),
        a.covered() ==> crate::vm::witness::rewind(a.state.open_look, a.state.trail@, mark(a.state.stack@[i as int])) == inl(
            a.prog,
            a.state.stack@.subrange(0, i as int),
        ) && frame_wt(a.prog, a.whole@, a.input.at as int, a.state.stack@[i as int], alpha(a.state.stack@.subrange(0, i as int)))
            && 0 <= pc < a.prog.insts@.len() && plain_look(a.prog.insts@[pc as int]) && alpha(a.state.stack@) == alpha(
            a.state.stack@.subrange(0, i as int),
        ).push((pc as int, orig as int)) && alpha(a.state.stack@).drop_last() =~= alpha(a.state.stack@.subrange(0, i as int)),
        mark(a.state.stack@[i as int]) == trail,
        // Its assertion, non-atomic.
        (pc as int) < a.prog.insts@.len() && is_assertion(*asr, a.prog.insts@[pc as int]),
        asr.end == a.pc,
        !(asr.look.atomic || asr.look.negated || asr.cond_no is Some),
        outer is Some,
        // A `(*scan_substring:)`'s subject put back (`restore_subject`).
        asr.look.kind is ScanSubstring ==> u.same_run(&a) && u.state.trail@ == a.state.trail@ && u.pos == a.pos,
        !(asr.look.kind is ScanSubstring) ==> u == a,
        // VS-scs: from the restore frame above the open frame.
        asr.look.kind is ScanSubstring ==> scs::scs_put_back(&a, &u, i as int) && scanned_end == a.input.subject@.len(),
        u.covered() ==> outer == Some(inl(u.prog, a.state.stack@.subrange(0, i as int))),
        // The end recorded as inspected (`Machine::note_used`).
        old(m).last_used == u.last_used,
        old(m).kept_cfg(&u),
        old(m).start_used == u.start_used,
        old(m).heap_same(&u),
        old(m).same_run(&u),
        old(m).input == u.input,
        old(m).pos == u.pos,
        old(m).same_vecs(&u),
        old(m).window(),
        old(m).above_floor(orig),
        i < old(m).state.stack@.len(),
        scanned_end <= old(m).attempt_end(),
    ensures
        r is Ok ==> final(m).step_from(&a),
        r matches Ok(s) ==> final(m).step_wt(&a, a.prog.insts@[a.pc as int], s),
        gg ==> look_end_g(&a, final(m), r),
{
    proof {
        reveal(look_end_g);
        reveal(err_g);
        reveal(Machine::step_wt);
    }
    let ghost mn = *m;
    let ghost sg = a.looks();
    proof {
        // The lookaround the state model runs here is no
        // `(*scan_substring:)`, so its subject was not put back.
        if gg && n_top(*a.prog, pc as int) {
            lemma_n_top(*a.prog, pc as int);
        }
        if gg && scs::s_top(*a.prog, pc as int) {
            scs::lemma_s_top(*a.prog, pc as int);
        }
    }
    charge(m, walked)?;
    let ghost mc = *m;
    proof {
        // VS-napl: the closed frame's push may meet a limit, a step's.
        reveal(hit_g);
    }
    proof {
        // VS-napl-acc: the closed frame's span nests.
        if m.covered() {
            crate::vm::exec::lemma_vec_len(&m.state.stack);
            crate::vm::witness::lemma_stack_spans(m.prog, m.whole@, m.input.at as int, m.state.stack@);
            crate::vm::spec_napl::lemma_reclose_spans(
                m.prog,
                m.state.stack@,
                i as int,
                Frame::Group { kind: GroupKind::Look, pc: start as u32, pos: i, trail: 0, aux: CLOSED },
            );
        }
    }
    if matches!(asr.look.kind, LookKind::ScanSubstring { .. }) {
        let rs = reclose_scs(m, start, i, scanned_end, outer);
        proof {
            // VS-scs: a limit error is one two steps from `a` account for.
            if let Err(e) = rs {
                if limit_code(e) && gg {
                    reveal(scs::s_top);
                    assert(mc.over(e, 1));
                    assert(a.over(e, 1));
                    // #2108: and its `LookEnd` is no group lookaround's.
                    if crate::vm::spec_scs::g_end(*a.prog, a.pc as int) && scs::s_top(*a.prog, start as int) {
                        scs::lemma_s_top(*a.prog, start as int);
                        crate::vm::spec_scs::lemma_g_end_not_scs(*a.prog, start as int, a.pc as int);
                    }
                }
            }
        }
        rs?;
    } else {
        proof {
            lemma_frame_wt(m.prog, m.whole@, m.input.at as int, Frame::Group { kind: GroupKind::Look, pc: start as u32, pos: i, trail: 0, aux: CLOSED }, m.looks());
        }
        reclose(m, start, i, outer)?;
    }
    let ghost mr = *m;
    let target = verdict(m, asr, true, orig)?;
    proof {
        if m.covered() {
            assert(m.looks() == sg.drop_last());
            assert(m.settled());
        }
        if gg && n_top(*a.prog, pc as int) {
            lemma_napl_ended(&a, &mn, &mc, &mr, &*m, i as int, pc, orig);
        }
        if gg && scs::s_top(*a.prog, pc as int) {
            scs::lemma_scs_ended(&a, &u, &mn, &mc, &mr, &*m, i as int, pc, orig);
        }
    }
    Ok(to_step(target))
}

/// [`look_behind`] far enough from the start of the subject, from `a` (the
/// machine at the `LookStart`), after the walk back to `start` over `chars`
/// characters, at least `min`: it opens the assertion, with a retry frame
/// for the shorter lengths, and goes on into the body at `start`. An exec
/// function of its own (VS-napl), as [`behind_short`] is.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
pub(super) fn behind_open<'a, 's, U: CodeUnit>(
    m: &mut Machine<'a, 's, U>,
    asr: &Assertion,
    pc: usize,
    orig: usize,
    start: usize,
    chars: usize,
    min_n: usize,
    Ghost(a): Ghost<Machine<'a, 's, U>>,
    Ghost(min): Ghost<u32>,
    Ghost(max): Ghost<u32>,
) -> (r: Result<Step, i32>)
    requires
        // `look_behind`'s.
        a.window(),
        (a.pc as int) < a.prog.insts@.len(),
        is_assertion(*asr, a.prog.insts@[a.pc as int]),
        a.cur_wt(),
        a.covered() ==> !excluded(a.prog.insts@[a.pc as int]),
        pc == a.pc && orig == a.pos,
        // The walk back (`step_back`).
        start <= orig,
        start == orig || a.floor <= start,
        orig <= a.input.subject@.len(),
        // VS-lbu: and in UTF mode for a zero-length one (`look_behind`, through
        // `spec_lbu::lemma_walk_zero`).
        !a.prog.utf || max == 0 ==> start + chars == orig && ({
            let room = if a.floor <= orig {
                orig - a.floor
            } else {
                0
            };
            chars == if max <= room {
                max as int
            } else {
                room
            }
        }),
        a.prog.utf ==> (start as int, chars as int) == back_from(*a.prog, view_c(&a), orig as int, max as int),
        // VS-lbu-c: and in UTF mode it takes at most `max` characters
        // (`look_behind`, through `spec_lbu::lemma_walk_most`).
        a.prog.utf && max > 0 ==> chars <= max,
        same_but_reread(&*old(m), &a),
        old(m).reread@ == a.reread@ + (a.pos - start),
        min_n as int == min as int,
        chars >= min_n,
    ensures
        r is Ok ==> final(m).step_rr(&a),
        r matches Ok(s) ==> final(m).step_wt(&a, a.prog.insts@[a.pc as int], s),
        min == max && !a.prog.utf && a.pos <= a.input.subject@.len() && a.pos < a.floor + min && asr.cond_no is None
            ==> look1_short(&a, final(m), r, asr.look.negated, asr.end),
        min == max && a.prog.utf && a.pos <= a.input.subject@.len() && back_from(*a.prog, view_c(&a), a.pos as int, max as int).1
            < min && asr.cond_no is None ==> look1_short(&a, final(m), r, asr.look.negated, asr.end),
        asr.look.kind == (LookKind::Behind { min, max }) && min == max && (asr.cond_no is None && (asr.look.atomic
            || asr.look.negated) || asr.cond_no is Some && (!a.prog.utf || max == 0)) ==> (r is Ok ==> look_g_started(
            &a,
            final(m),
            r,
        )) && final(m).charged_np(&a, r),
        asr.look.kind == (LookKind::Behind { min, max }) && min == max && asr.cond_no is None && !asr.look.atomic
            && !asr.look.negated ==> (r matches Err(e) ==> (limit_code(e) ==> a.over(e, 1))),
        asr.look.kind == (LookKind::Behind { min, max }) && min == max && asr.cond_no is None && !asr.look.atomic
            && !asr.look.negated && r is Ok ==> napl_started(&a, final(m), r),
        // VS-vlb part 2: a variable-length one's, as `vlb::vlb_started` says.
        asr.look.kind == (LookKind::Behind { min, max }) && crate::vm::spec_vlb::look_v_at(*a.prog, a.pc as int) ==> (r matches Err(
            e,
        ) ==> (limit_code(e) ==> a.over(e, 1))),
        asr.look.kind == (LookKind::Behind { min, max }) && crate::vm::spec_vlb::look_v_at(*a.prog, a.pc as int) && r is Ok
            ==> vlb::vlb_started(&a, final(m), r),
{
    hide(back_spec);
    // VS-nlw (#2132): the assertion's instruction read once, below, and
    // neither `excluded` nor `view_c` unfolded, which keeps this prover
    // under its rlimit once `Inst` grew a variant.
    hide(is_assertion);
    hide(crate::vm::witness::excluded);
    hide(view_c);
    // #1879: the window only where it is read, which keeps this prover
    // under its rlimit once `Machine` grew a field.
    hide(Machine::window);
    // VS-napl-acc: nor the pushes' spans (`lemma_behind_frame_wt` gives them).
    hide(crate::vm::spec_napl::spans_push);
    // VS-nlw (#2132): nor what a short one leaves; this exit is never one
    // (`chars >= min`).
    hide(look1_short);
    // N-lb-0 (#2402): nor the UTF walk back, which the postcondition
    // reads only as the precondition states it.
    hide(crate::vm::spec::back_from);
    proof {
        assert(a.floor <= a.pos && a.pos <= a.whole@.len() && m.window()) by {
            reveal(Machine::window);
        }
        assert(a.prog.insts@[a.pc as int] matches Inst::LookStart { look, .. } && look == asr.look) by {
            reveal(is_assertion);
        }
    }
    let ghost walked = *m;
    let min = min_n;
    proof {
        if min == max && !a.prog.utf && a.pos <= a.input.subject@.len() && a.pos < a.floor + min {
            assert(false);
        }
        lemma_behind_frame_wt(&a, &*m, orig, OPEN);
    }
    proof {
        // VS-vlb part 2: a limit the open frame meets is one a step accounts for.
        vlb::lemma_vlb_hit_over(&a, &*m);
    }
    open(m, asr, pc, orig)?;
    let ghost mo = *m;
    let ghost g = asr.look.kind == (LookKind::Behind { min: min as u32, max }) && min as int == max as int && (
    asr.cond_no is None && (asr.look.atomic || asr.look.negated) || asr.cond_no is Some && (!a.prog.utf || max == 0));
    let left = chars - min;
    if left > 0 {
        let aux = RETRY.checked_add(left).ok_or(INTERNAL)?;
        proof {
            assert(m.looks().drop_last() =~= a.looks());
            // One length: no shorter one to retry (N-lb-0, #2402: so
            // none of the one-length conjuncts is read here).
            assert(min as int != max as int);
            assert(!g);
            lemma_behind_frame_wt(&a, &*m, start, aux);
        }
        proof {
            // VS-vlb part 2: and one the retry frame meets, two.
            if crate::vm::spec_vlb::look_v_at(*a.prog, a.pc as int) {
                vlb::lemma_vlb_push_over(&a, &walked, &mo);
            }
        }
        m.push_group(GroupKind::Look, pc, start, aux)?;
    }
    let ghost mp = *m;
    m.pos = start;
    proof {
        // VS-nlw (#2132): the Ok exit's conjuncts in a prover of their own,
        // which keeps this one under its rlimit once `Inst` grew a variant.
        lemma_behind_open_end(&a, &walked, &mo, &mp, &*m, *asr, start, chars, min as u32, max);
    }
    Ok(Step::Next)
}

/// [`look_behind`] too close to the start of the subject, from `a` (the
/// machine at the `LookStart`), after the walk back to `start` over `chars`
/// characters, fewer than `min`: the body cannot match. Upstream finds that
/// out inside the assertion's `match()` call (`OP_REVERSE`), so it is
/// charged as one. An exec function of its own (VS-napl), so that
/// `look_behind`'s prover does not carry this exit's cases.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
pub(super) fn behind_short<'a, 's, U: CodeUnit>(
    m: &mut Machine<'a, 's, U>,
    asr: &Assertion,
    orig: usize,
    Ghost(start): Ghost<usize>,
    Ghost(chars): Ghost<usize>,
    Ghost(a): Ghost<Machine<'a, 's, U>>,
    Ghost(min): Ghost<u32>,
    Ghost(max): Ghost<u32>,
) -> (r: Result<Step, i32>)
    requires
        // `look_behind`'s.
        a.window(),
        (a.pc as int) < a.prog.insts@.len(),
        is_assertion(*asr, a.prog.insts@[a.pc as int]),
        a.cur_wt(),
        a.covered() ==> !excluded(a.prog.insts@[a.pc as int]),
        orig == a.pos,
        // The walk back (`step_back`).
        start <= orig,
        start == orig || a.floor <= start,
        orig <= a.input.subject@.len(),
        !a.prog.utf ==> start + chars == orig && ({
            let room = if a.floor <= orig {
                orig - a.floor
            } else {
                0
            };
            chars == if max <= room {
                max as int
            } else {
                room
            }
        }),
        a.prog.utf ==> (start as int, chars as int) == back_from(*a.prog, view_c(&a), orig as int, max as int),
        same_but_reread(&*old(m), &a),
        old(m).reread@ == a.reread@ + (a.pos - start),
        (chars as int) < min as int,
    ensures
        r is Ok ==> final(m).step_rr(&a),
        r matches Ok(s) ==> final(m).step_wt(&a, a.prog.insts@[a.pc as int], s),
        min == max && !a.prog.utf && a.pos <= a.input.subject@.len() && a.pos < a.floor + min && asr.cond_no is None
            ==> look1_short(&a, final(m), r, asr.look.negated, asr.end),
        min == max && a.prog.utf && a.pos <= a.input.subject@.len() && back_from(*a.prog, view_c(&a), a.pos as int, max as int).1
            < min && asr.cond_no is None ==> look1_short(&a, final(m), r, asr.look.negated, asr.end),
        // VS-lbu-c: in UTF mode too, where the walk back stopped short.
        asr.look.kind == (LookKind::Behind { min, max }) && min == max && (asr.cond_no is None && (asr.look.atomic
            || asr.look.negated) || asr.cond_no is Some && (!a.prog.utf || max == 0)) ==> (r is Ok ==> look_g_started(
            &a,
            final(m),
            r,
        )) && final(m).charged_np(&a, r),
        asr.look.kind == (LookKind::Behind { min, max }) && min == max && asr.cond_no is None && !asr.look.atomic
            && !asr.look.negated ==> (r matches Err(e) ==> (limit_code(e) ==> a.over(e, 1))),
        asr.look.kind == (LookKind::Behind { min, max }) && min == max && asr.cond_no is None && !asr.look.atomic
            && !asr.look.negated && r is Ok ==> napl_started(&a, final(m), r),
        // VS-vlb part 2: a variable-length one's, as `vlb::vlb_started` says.
        asr.look.kind == (LookKind::Behind { min, max }) && crate::vm::spec_vlb::look_v_at(*a.prog, a.pc as int) ==> (r matches Err(
            e,
        ) ==> (limit_code(e) ==> a.over(e, 1))),
        asr.look.kind == (LookKind::Behind { min, max }) && crate::vm::spec_vlb::look_v_at(*a.prog, a.pc as int) && r is Ok
            ==> vlb::vlb_started(&a, final(m), r),
{
    hide(back_spec);
    let ghost walked = *m;
    charge(m, 1)?;
    let ghost mc = *m;
    let t = verdict(m, asr, false, orig)?;
    proof {
        lemma_behind_short_rr(&a, &walked, &mc, &*m, start);
        reveal(Machine::snaps_kept);
        assert(m.config() == a.config()) by {
            assert(m.config().regs =~= a.config().regs);
            assert(m.config().slots =~= a.config().slots);
        }
        let s = match t {
            Some(x) => Step::Goto(x),
            None => Step::Fail,
        };
        lemma_behind_short_wt(&a, &*m, *asr, t);
        // VS-vlb part 2: a variable-length one too near the floor fails at
        // once, as `vlb::vlb_started` says.
        if asr.look.kind == (LookKind::Behind { min, max }) && crate::vm::spec_vlb::look_v_at(*a.prog, a.pc as int) {
            assert(m.step_charged_np(&a) && look1_kept(&a, &*m));
            crate::vm::spec_vlbu::lemma_walk_m(&a, start as int, chars as int, max);
            vlb::lemma_vlb_short(&a, &*m, t, chars as int);
        }
        if asr.look.kind == (LookKind::Behind { min, max }) && min == max && (!a.prog.utf || asr.cond_no is None) {
            assert(m.step_charged_np(&a) && look1_kept(&a, &*m));
            if asr.cond_no is None {
                lemma_g_behind_short(&a, &*m, Ok(s), asr.look.negated, asr.end);
            } else {
                // VS-look-cond: the condition's verdict for a failed
                // body.
                lemma_c_behind_short(&a, &*m, Ok(s));
            }
            // VS-napl: a non-atomic one fails at once, a step's worth.
            // N-lb-w (#2402): in UTF mode too, where the walk stopped short.
            if asr.cond_no is None && !asr.look.atomic && !asr.look.negated {
                assert(napl_started(&a, &*m, Ok(s))) by {
                    reveal(napl_started);
                    reveal(crate::vm::spec_napl::napl_u_started);
                }
            }
        }
    }
    // Upstream's `OP_REVERSE` fails before it moves outside UTF mode, so
    // the frame's return records the assertion's position as used, for
    // the recursion loop check (#2078). In UTF mode it fails where its
    // walk back stopped, at the floor, below what is recorded already.
    if !m.prog.utf {
        m.note_used(orig);
        proof {
            // What the verdict's step said holds over the machine noted.
            reveal(Machine::step_wt);
            reveal(vlb::vlb_started);
            reveal(look_g_started);
            reveal(crate::vm::spec_lbu::look_u_started);
            reveal(napl_started);
        }
    }
    Ok(to_step(t))
}

/// [`behind_open`]'s exit into the body, from `a` (the machine at the
/// `LookStart`): `w` is `a` with the walk back to `start` over `chars`
/// characters recorded, `o` it with the open frame pushed (`open`), `p`
/// that or it with the retry frame pushed too when a shorter length is
/// left (`push_group`), and `b` it moved back to `start`. Its conjuncts
/// of `behind_open`'s postcondition, in a prover of their own (VS-nlw,
/// #2132), so that `behind_open` takes them as they are.
#[verifier::spinoff_prover]
#[allow(clippy::too_many_arguments)]
proof fn lemma_behind_open_end<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    w: &Machine<'a, 's, U>,
    o: &Machine<'a, 's, U>,
    p: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    asr: Assertion,
    start: usize,
    chars: usize,
    min: u32,
    max: u32,
)
    requires
        // `behind_open`'s.
        a.window(),
        (a.pc as int) < a.prog.insts@.len(),
        a.prog.insts@[a.pc as int] matches Inst::LookStart { look, .. } && look == asr.look,
        a.covered() ==> !excluded(a.prog.insts@[a.pc as int]),
        start <= a.pos,
        start == a.pos || a.floor <= start,
        a.pos <= a.input.subject@.len(),
        !a.prog.utf || max == 0 ==> start + chars == a.pos && ({
            let room = if a.floor <= a.pos {
                a.pos - a.floor
            } else {
                0
            };
            chars == if max <= room {
                max as int
            } else {
                room
            }
        }),
        a.prog.utf ==> (start as int, chars as int) == back_from(*a.prog, view_c(a), a.pos as int, max as int),
        a.prog.utf && max > 0 ==> chars <= max,
        chars >= min,
        same_but_reread(w, a),
        w.reread@ == a.reread@ + (a.pos - start),
        // `open`'s.
        o.spent(w) && o.credit() < w.credit() && o.pc == w.pc,
        o.measure() < w.measure(),
        w.covered() ==> o.settled(),
        o.looks() == w.looks().push((a.pc as int, a.pos as int)) && o.pos == w.pos,
        asr.look.atomic || asr.look.negated || asr.cond_no is Some ==> look_opened(w, o, a.pc as int, a.pos as int),
        asr.look.atomic || asr.look.negated || asr.cond_no is Some ==> o.charged(w, Ok::<(), i32>(())),
        !(asr.look.atomic || asr.look.negated || asr.cond_no is Some) ==> look_opened(w, o, a.pc as int, a.pos as int)
            && o.within(w, 2),
        // `push_group`'s, for the retry frame.
        chars - min + RETRY <= usize::MAX,
        chars - min > 0 ==> p.state.stack@ == o.state.stack@.push(
            Frame::Group {
                kind: GroupKind::Look,
                pc: a.pc as u32,
                pos: start,
                trail: o.state.trail@.len() as usize,
                aux: (RETRY + (chars - min)) as usize,
            },
        ) && p.spent(o) && p.credit() < o.credit() && p.pc == o.pc && p.looks() == o.looks() && p.state.open_look
            == o.state.open_look && p.state.trail@ == o.state.trail@ && (p.settled() <==> o.settled()) && p.pos == o.pos
            && p.input == o.input && p.same_ext(o) && p.measure() < o.measure() && p.push_charged(o, Ok::<(), i32>(()))
            && p.state_kept(o) && p.whole == o.whole && p.floor == o.floor && p.true_end_extra == o.true_end_extra
            && p.prog == o.prog,
        chars - min <= 0 ==> *p == *o,
        // `m.pos = start`.
        same_but_pos(b, p),
        b.pos == start,
    ensures
        b.step_rr(a),
        b.step_wt(a, a.prog.insts@[a.pc as int], Step::Next),
        asr.look.kind == (LookKind::Behind { min, max }) && crate::vm::spec_vlb::look_v_at(*a.prog, a.pc as int)
            ==> vlb::vlb_started(a, b, Ok::<Step, i32>(Step::Next)),
        asr.look.kind == (LookKind::Behind { min, max }) && min == max && asr.cond_no is None && !asr.look.atomic
            && !asr.look.negated ==> napl_started(a, b, Ok::<Step, i32>(Step::Next)),
        asr.look.kind == (LookKind::Behind { min, max }) && min == max && (asr.cond_no is None && (asr.look.atomic
            || asr.look.negated) || asr.cond_no is Some && (!a.prog.utf || max == 0)) ==> look_g_started(
            a,
            b,
            Ok::<Step, i32>(Step::Next),
        ) && b.charged_np(a, Ok::<Step, i32>(Step::Next)),
{
    lemma_behind_open_rr(a, w, o, p, b, start);
    lemma_behind_open_wt(a, b);
    // VS-vlb part 2: a variable-length one's, its mark and its retry
    // frame pushed.
    if asr.look.kind == (LookKind::Behind { min, max }) && crate::vm::spec_vlb::look_v_at(*a.prog, a.pc as int) {
        crate::vm::spec_vlbu::lemma_walk_m(a, start as int, chars as int, max);
        vlb::lemma_vlb_open(a, w, o, p, b, chars as int, start as int);
    }
    // VS-napl: a non-atomic one's, its two steps' fuel.
    if asr.look.kind == (LookKind::Behind { min, max }) && min == max && asr.cond_no is None
        && !asr.look.atomic && !asr.look.negated {
        // N-lb-w (#2402): in UTF mode, to where the walk ended.
        if !(a.prog.utf && max > 0) {
            assert(a.pos - a.floor >= max as int);
        }
        lemma_n_behind_open(a, w, o, b, max);
    }
    if asr.look.kind == (LookKind::Behind { min, max }) && min == max && (asr.cond_no is None && (asr.look.atomic
        || asr.look.negated) || asr.cond_no is Some && (!a.prog.utf || max == 0)) {
        // VS-group: the open frame pushed, then back by the length
        // (VS-lbu-c: in UTF mode, to where the walk ended).
        if !(a.prog.utf && max > 0) {
            assert(a.pos - a.floor >= max as int);
        }
        lemma_g_behind_open(a, w, o, b, max);
    }
}

} // verus!
