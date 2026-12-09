//! VS-napl's split of [`Machine::run`]'s step errors into a prover of
//! their own (#1796): what `Machine::step` ensures, as one opaque fact
//! ([`step_post`]), and what a limit error of the step is in the state
//! model ([`lemma_step_errs`]). A child module of `exec`, so that it reads
//! the run's private invariant and lemmas as they are.
#[allow(unused_imports)]
use super::*;
#[allow(unused_imports)]
use vstd::prelude::*;

verus! {

/// What [`Machine::step`] ensures of a step from `a` to `b` at `inst`,
/// as one opaque fact (VS-napl), so that the run loop's step-error lemma
/// ([`lemma_step_errs`]) reads it on a prover of its own.
#[verifier::opaque]
#[verifier::prophetic]
pub(super) open spec fn step_post<'a, 's, U: CodeUnit, const MEMO: bool>(a: &Machine<'a, 's, U>, b: &Machine<'a, 's, U>, r: Result<Step, i32>, inst: Inst) -> bool {
    &&& (r is Ok ==> b.step_rr(a))
    &&& (!(inst is LookStart || inst is ScriptRun) ==> (r is Ok ==> b.step_from(a)))
    &&& (r matches Ok(s) ==> b.step_wt(a, inst, s))
    &&& (r matches Ok(Step::Next) && inst.repeatable_possessive() ==> item_move(
        a.prog,
        a.whole@,
        inst,
        a.pos as int,
        b.pos as int,
    ))
    &&& (simple_body(inst) ==> (r is Ok ==> b.heap_same(a)))
    &&& (simple_body(inst) ==> (r is Ok ==> b.same_run(a)))
    &&& (consumes(a.prog, inst) ==> (r is Ok ==> b.same_run(a)))
    &&& (r matches Ok(Step::Next) && consumes(a.prog, inst) ==> a.pos < b.pos
        <= a.input.subject@.len() && b.input == a.input)
    &&& (a.local_stepped(b, r, inst))
    &&& (a.reads_ok(b, r, inst))
    &&& (a.boundary_stepped(b, r, inst))
    &&& (a.anchor_stepped(b, r, inst))
    &&& (a.control_stepped(b, r, inst, MEMO))
    &&& (a.match_stepped(b, r, inst))
    &&& (a.state_stepped(b, r, inst))
    &&& (a.rep_stepped(b, r, inst, MEMO))
    &&& (local_item(inst) ==> b.quiet(a, r))
    &&& (ref_any(*a.prog, inst) ==> a.ref_stepped(b, r, inst))
    &&& (!MEMO && (specified_inst(inst) || state_inst(inst) || ref_any(*a.prog, inst)) && rep_charged(*a.prog, a.pc as int, inst)
        ==> b.charged(a, r))
    &&& (state_inst(inst) ==> (r is Ok ==> b.snaps_kept(a) && b.pc == a.pc
        && b.input == a.input && b.in_scs == a.in_scs && b.same_ext(
        a,
    ) && b.state.stack@ == a.state.stack@))
    // VS-look: a one-step lookaround is decided in its step, and a
    // `LookEnd` with no assertion open is an error, not a limit's.
    &&& (groups::look1_on(a, inst) ==> groups::look1_stepped(a, b, r) && b.charged_np(
        a,
        r,
    ))
    &&& (inst is LookEnd && groups::no_open_look(a.stack_seq()) ==> (r matches Err(e) && !limit_code(e)))
    // VS-group: an atomic group's start and end (`assert::step`),
    // each a step's worth.
    &&& (inst is AtomicStart ==> (r is Ok ==> groups::atomic_started(a, b, r)))
    &&& (inst is AtomicEnd ==> (r is Ok ==> groups::atomic_ended(a, b, r)))
    &&& (!MEMO && (inst is AtomicStart || inst is AtomicEnd) ==> b.charged(a, r))
    // VS-group: a lookaround the state model runs as a group, and a
    // `LookEnd` over the frames of the groups it runs.
    &&& (crate::vm::spec::look_g_at(*a.prog, a.pc as int) && inst == a.prog.insts@[a.pc as int]
        ==> (r is Ok ==> groups::look_g_started(a, b, r)) && b.charged_np(a, r))
    // VS-look-cond: so does an assertion condition, and a `LookEnd`
    // may end one.
    &&& (inst is LookStart && groups::cond_at(*a.prog, a.pc as int) && inst == a.prog.insts@[a.pc as int] ==> (r is Ok ==> groups::look_g_started(a, b, r)) && b.charged_np(
        a,
        r,
    ))
    // VS-napl: a non-atomic lookaround's start, for two steps' fuel.
    &&& (inst is LookStart && crate::vm::spec_napl::look_n_hid(*a.prog, a.pc as int) && inst
        == a.prog.insts@[a.pc as int] ==> groups::napl_started(a, b, r) && (r matches Err(
        e,
    ) ==> (limit_code(e) ==> a.over(e, 1))))
    // VS-scs: a scan_substring's start, for three steps' fuel.
    &&& (inst is LookStart && crate::vm::spec_scs::scs_hid(*a.prog, a.pc as int) && inst == a.prog.insts@[a.pc as int]
        ==> groups::scs::scs_started(a, b, r))
    // VS-vlb part 2: a variable-length lookbehind's start, for two steps' fuel.
    &&& (inst is LookStart && crate::vm::spec_vlb::vlb_hid(*a.prog, a.pc as int) && inst == a.prog.insts@[a.pc as int]
        ==> groups::vlb::vlb_started(a, b, r))
    &&& (inst is LookEnd && groups::frames_g(*a.prog, a.stack_seq()) && (a.covered()
        || !crate::vm::spec_scs::nc_prog(*a.prog)) ==> groups::look_end_g(
        a,
        b,
        r,
    ))
    // VS-verbs: an unnamed verb pushes its frame, a step's worth.
    &&& ((a.pc as int) < a.prog.insts@.len() && a.prog.insts@[a.pc as int] == inst
        && verb_kind(*a.prog, a.pc as int) is Some ==> verbs::verb_pushed(a, b, r)
        && b.charged(a, r))
    // VS-mark-b, part 2g: a mark-setting verb, a step's worth.
    &&& ((a.pc as int) < a.prog.insts@.len() && a.prog.insts@[a.pc as int] == inst
        && crate::vm::spec::mark_name(*a.prog, a.pc as int) is Some ==> b.charged(a, r))
    // VS-accept-b: an unnamed `(*ACCEPT)` over the frames of groups
    // the state model runs (VS-accept-c: with recursion too).
    &&& ((a.pc as int) < a.prog.insts@.len() && a.prog.insts@[a.pc as int] == inst
        && accept_at(*a.prog, a.pc as int) && groups::frames_g(*a.prog, a.stack_seq())
        && (a.covered() || !crate::vm::spec_scs::nc_prog(*a.prog))
        ==> b.charged(a, r) && (rec_ok_acc(a) ==> verbs::accept_stepped(a, b, r)))
    // VS-cond: a condition on the capture state steps as the state
    // model says and charges nothing.
    &&& (cond_done(a, b, r, inst))
    // VS-count: a counted group's test or an empty-iteration check
    // steps as the state model says, a step's worth.
    &&& (count_done(a, b, r, inst))
    // VS-recurse-b: a call or a called group's end steps as
    // `recurse::rec_stepped` says, its fuel's worth.
    &&& (rec_inst(inst) ==> recurse::rec_stepped(a, b, r, inst))
    &&& (rec_inst(inst) ==> (r matches Err(e) ==> (limit_code(e) ==> a.over(e, recurse::vm_units(a, inst) - 1))))
    // VS-sr-b: a script run's check (`script_run::step`).
    &&& (inst matches Inst::ScriptRun { reg } ==> script_run::sr_stepped(a, b, r, reg))
    // VS-X-b: a lone `\X` (`unicode::ext_grapheme`); and every step
    // keeps a sound Regional_Indicator cache sound.
    &&& (inst is ExtGrapheme ==> unicode::xg_stepped(a, b, r))
    // VS-R: a lone `\R` (`unicode::any_newline`).
    &&& (inst is AnyNewline ==> unicode::nl_stepped(a, b, r))
    // VS-callout: a callout point with no callout function
    // (`callout::step`).
    &&& (inst matches Inst::Callout(n) && (n as int) < a.prog.callouts@.len() && !a.callout.present()
        ==> callout::co_stepped(a, b, r))
    &&& (r is Ok ==> ri_kept_m(a, b))
}

/// A limit error `e` of a step of [`Machine::run`] from `at` at `inst`,
/// `at` within `run.4` turns of the run's start `o` (VS8): one the state
/// model, not ended by then, accounts for, within the step's fuel. A
/// lemma of its own (VS-napl), so that `run`'s prover does not case on the
/// kinds of instruction for it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_step_errs<'a, 's, U: CodeUnit, const MEMO: bool>(
    o: &Machine<'a, 's, U>,
    at: &Machine<'a, 's, U>,
    mid: &Machine<'a, 's, U>,
    e: i32,
    inst: Inst,
    run: RunArgsC<U>,
    onm: bool,
    l0: int,
)
    requires
        // VS-mark-b, part 2f: and in the run with marks from the
        // attempt's last mark `l0`, for a program with a mark-setting verb.
        onm ==> run_inv_m(at, run.0, run.1, l0, run.2, run.3, run.4) && !crate::vm::spec::no_mark(run.0),
        step_post::<U, MEMO>(at, mid, Err::<Step, i32>(e), inst),
        !MEMO,
        0 <= at.pc < at.prog.insts@.len(),
        at.prog.insts@[at.pc as int] == inst,
        *at.prog == run.0,
        run_inv_c(at, run.0, run.1, run.2, run.3, run.4),
        at.within(o, run.4 as int),
        at.ext_ok(),
        ri_inv(run.0, at),
        groups::frames_g(run.0, at.stack_view()),
        look1_inst(run.0, at.pc as int) ==> at.partial == PartialMode::Off,
        crate::vm::spec_scs::nc_prog(run.0) ==> at.covered(),
    ensures
        crate::vm::spec::no_mark(run.0) && limit_code(e) ==> exists|n: nat| vm_run_cv(run.0, run.1, run.2, run.3, n) is None && #[trigger] o.over(e, n as int),
        onm && limit_code(e) ==> run_err_m(run.0, run.1, l0, run.2, run.3, o, e),
{
    reveal(step_post);
    reveal(groups::hit_g);
    reveal(groups::look_end_g);
    reveal(groups::cond_at);
    let p0 = run.0;
    reveal(groups::scs::scs_started);
    let nc = run.4;
    lemma_run_inv_c_open(at, run.0, run.1, run.2, run.3, nc);
    // VS-mark-b, part 2e: `lemma_co_pre` and `lemma_rep_charged_cv` ask
    // for `specified_cm`.
    crate::vm::spec::lemma_specified_cv_cm(p0);
    // A condition on the capture state (VS-cond), a counted group's test
    // and an empty-iteration check (VS-count) are handled on their own,
    // and so are a call and a called group's end (VS-recurse-b).
    // VS-look-cond: so is an assertion condition's start, and a
    // `LookEnd`'s put back of its match start may meet a limit
    // (`assert::hit_g`). VS-accept-b: so is an `(*ACCEPT)`. VS-sr-b: and a
    // script run's check. VS-X-b: and a lone `\X`. VS-cond-R: and a
    // recursion condition. VS-napl: and a non-atomic lookaround's start.
    let nl = inst is LookStart && crate::vm::spec_napl::look_n_hid(p0, at.pc as int);
    // VS-vlb part 2: and a variable-length lookbehind's start.
    let vl = inst is LookStart && crate::vm::spec_vlb::vlb_hid(p0, at.pc as int);
    crate::vm::spec_vlb::lemma_vlb_hid(p0, at.pc as int);
    crate::vm::spec_napl::lemma_look_n_hid(p0, at.pc as int);
    // VS-scs: and a scan_substring's start and end.
    let ns = inst is LookStart && crate::vm::spec_scs::scs_hid(p0, at.pc as int);
    let ne = scs_end_inst(at, inst);
    crate::vm::spec_scs::lemma_scs_hid(p0, at.pc as int);
    // A scan_substring program has no one-step lookaround but a lookahead
    // (#2047), and in any other the view is not a scanned group's
    // (`assert::look1_on`).
    if crate::vm::spec_scs::scs_prog(p0) {
        crate::vm::spec_scs::lemma_scs_prog(p0);
    }
    if !(inst is Cond) && !count_inst(inst) && !rec_inst(inst) && !look_c_at(p0, at.pc as int) && !accept_at(p0, at.pc as int)
        && !(inst is ScriptRun) && !(inst is ExtGrapheme) && !(inst is AnyNewline) && !nl && !vl && !(inst is Callout) && !ns && !ne
        // VS-mark-b, part 2g: a mark-setting verb charges a step's worth
        // (`step_post`).
        && crate::vm::spec::mark_name(p0, at.pc as int) is None {
        crate::vm::spec::lemma_specified_cm_at_nc(p0, at.pc as int);
    }
    // VS-callout: and a callout point, which with no callout function
    // (`ri_inv`) steps on.
    if inst is Callout {
        lemma_ri_inv_co(run.0, at);
        lemma_co_pre(at);
    }
    // VS-R: and a lone `\R`.
    if accept_at(p0, at.pc as int) || inst is ScriptRun || inst is ExtGrapheme || inst is AnyNewline {
        crate::vm::spec::lemma_specified_cm_at(p0, at.pc as int);
    }
    // VS-vlb part 2: a failing variable-length lookbehind's `LookEnd`
    // whose charge of the frames its scan walked met the match limit.
    if inst is LookEnd && groups::vlb::vlb_hit(at, e) {
        lemma_vlb_end_errs(o, at, inst, run, e);
    }
    // GB1 item 14 (#1356): a `RepeatOne` the state model admits charges a
    // step's worth.
    lemma_rep_charged_cv(p0, at.pc as int);
    lemma_turn_errs(o, at, nc as int);
    // VS-recurse-b: a recursion's step takes its fuel's turns (VS8).
    if rec_inst(inst) {
        lemma_rec_errs(o, at, inst, run);
    }
    // VS-sr-b: so does a script run's check.
    if inst is ScriptRun {
        lemma_sr_errs(o, at, inst, run);
    }
    // VS-napl: and a non-atomic lookaround's start.
    if nl {
        lemma_napl_errs(o, at, inst, run);
    }
    // VS-vlb part 2: and a variable-length lookbehind's start.
    if vl {
        reveal(groups::vlb::vlb_started);
        lemma_vlb_errs(o, at, inst, run);
    }
    if ns {
        lemma_scs_errs(o, at, inst, run);
    }
    if ne {
        lemma_scs_end_errs(o, at, inst, run);
    }
    // VS-scs: a scan_substring's end's limit is one its put back of the
    // match start meets (`assert::hit_g`) or one its two pushes account
    // for (`assert::scs::scs_hit`).
    if !crate::vm::spec::no_mark(p0) {
    } else if ne && limit_code(e) {
        lemma_run_inv_c_open(at, run.0, run.1, run.2, run.3, nc);
        if groups::hit_g(at, e) {
            assert(vm_run_cv(run.0, run.1, run.2, run.3, nc) is None && o.over(e, nc as int));
        } else {
            // VS-vlb part 2: no variable-length lookbehind's limit in a
            // scan_substring program.
            if groups::vlb::vlb_hit(at, e) {
                groups::vlb::lemma_vlb_hit_prog(at, e);
            }
            assert(groups::scs::scs_hit(at, e));
            assert(vm_run_cv(run.0, run.1, run.2, run.3, (nc + 1) as nat) is None && o.over(e, (nc + 1) as nat as int));
        }
    } else if limit_code(e) {
        // The other cases, each on its own.
        if ns {
            assert(exists|n: nat| vm_run_cv(run.0, run.1, run.2, run.3, n) is None && #[trigger] o.over(e, n as int));
        } else if inst is LookEnd {
            assert(exists|n: nat| vm_run_cv(run.0, run.1, run.2, run.3, n) is None && #[trigger] o.over(e, n as int));
        } else if inst is LookStart {
            assert(exists|n: nat| vm_run_cv(run.0, run.1, run.2, run.3, n) is None && #[trigger] o.over(e, n as int));
        } else {
            assert(exists|n: nat| vm_run_cv(run.0, run.1, run.2, run.3, n) is None && #[trigger] o.over(e, n as int));
        }
    }
    // VS-mark-b, part 2f: in the run with marks, the step's error is at
    // its last unit of fuel, where that run has not ended either.
    if onm && limit_code(e) {
        let u = turn_u(at, inst);
        lemma_step_errs_m(at, inst, run, l0);
        // VS-vlb part 2: no variable-length lookbehind's limit in a
        // program with a mark-setting verb.
        if groups::vlb::vlb_hit(at, e) {
            groups::vlb::lemma_vlb_hit_prog(at, e);
            crate::vm::spec_vlb::lemma_vlb_prog_m(p0);
        }
        assert(o.over(e, run.4 + u - 1));
        reveal(run_err_m);
        assert(vm_run_cm(run.0, run.1, l0, run.2, run.3, (run.4 + u - 1) as nat) is None);
    }
}

/// [`lemma_step_errs`] in the run with marks (VS-mark-b, part 2f): a
/// program with a mark-setting verb has no recursion, and the run with
/// marks from the start has not ended by a step's last unit of fuel
/// ([`turn_u`]): a one-unit step's at the turns taken, a script run's
/// check's (`spec::lemma_run_cm_sr`) and a non-atomic lookaround's start's
/// one short of its fuel.
#[verifier::spinoff_prover]
proof fn lemma_step_errs_m<'a, 's, U: CodeUnit>(at: &Machine<'a, 's, U>, inst: Inst, run: RunArgsC<U>, l0: int)
    requires
        run_inv_c(at, run.0, run.1, run.2, run.3, run.4),
        run_inv_m(at, run.0, run.1, l0, run.2, run.3, run.4),
        !crate::vm::spec::no_mark(run.0),
        0 <= at.pc < at.prog.insts@.len(),
        at.prog.insts@[at.pc as int] == inst,
    ensures
        !rec_inst(inst),
        turn_u(at, inst) >= 1,
        vm_run_cm(run.0, run.1, l0, run.2, run.3, (run.4 + turn_u(at, inst) - 1) as nat) is None,
        // VS-vlb part 2: no variable-length lookbehind's wide step.
        !vlb_wide(at, inst),
{
    let (p0, v0, c0, s0, nc) = run;
    lemma_run_inv_c_cm(at, p0, v0, c0, s0, nc);
    // VS-scs: no scan_substring's start or end.
    lemma_run_no_scs(at, run, inst);
    if !crate::vm::spec::no_recurse(p0) {
        crate::vm::spec::lemma_specified_cm_rec(p0);
    }
    assert(!crate::vm::spec::recurse_inst(p0.insts@[at.pc as int]));
    reveal(run_inv_m);
    let c = at.config();
    let sn = snaps_of(at);
    let la = last_mark(at);
    let u = turn_u(at, inst);
    assert(c.pc == at.pc);
    if inst is ScriptRun {
        crate::vm::spec::lemma_run_cm_sr(p0, v0, la, c, sn, 0);
    } else if inst is LookStart && crate::vm::spec_napl::look_n_hid(p0, at.pc as int) {
        reveal(crate::vm::spec_napl::look_n_hid);
        crate::vm::spec_napl::lemma_look_n_apart(p0, c.pc);
        crate::vm::spec_napl::lemma_napl_not_g(p0, v0, c, sn);
        assert(vm_run_cm(p0, v0, la, c, sn, 1) is None) by {
            reveal_with_fuel(vm_run_cm, 1);
            assert(crate::vm::spec::mark_name(p0, c.pc) is None);
            assert(verb_kind(p0, c.pc) is None);
            assert(!accept_at(p0, c.pc));
            assert(!crate::vm::spec::local_item(inst) && !state_inst(inst));
            assert(crate::vm::spec_napl::napl_cost(p0, c) == 2);
        }
    } else {
        reveal_with_fuel(vm_run_cm, 1);
    }
    assert(vm_run_cm(p0, v0, la, c, sn, (u - 1) as nat) == vm_run_cm(p0, v0, l0, c0, s0, (u - 1) as nat + nc));
}

impl<'a, 's, U: CodeUnit> Machine<'a, 's, U> {
    /// The head of `Machine::greedy_keep`: the give-back's charge (a match
    /// call for each, #2240, but only the run's first for a `declined`
    /// repeat, one upstream possessifies, ABI-029; only the run's first
    /// checks the depth and the heap, as the frame stays at the same
    /// height, so a later one's checks would check the same again),
    /// then the repeat frame's end moved to `back`, with what the rest of
    /// `greedy_keep` reads of the machine. An exec function of its own
    /// (VS-napl), so that `greedy_keep`'s prover takes these as they are.
    #[inline(always)]
    #[verifier::spinoff_prover]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn keep_head(&mut self, back: usize, charged_one: bool, declined: bool, Ghost(pc): Ghost<u32>, Ghost(floor): Ghost<usize>, Ghost(p0): Ghost<int>) -> (r: Result<(), i32>)
        requires
            old(self).window(),
            old(self).floor <= floor < back,
            old(self).state.stack@.len() > 0,
            old(self).state.stack@.last() matches Frame::Repeat { pc: fpc, aux: faux, .. } && fpc == pc && faux == floor,
            old(self).covered() ==> repeat_from(old(self).prog, old(self).whole@, old(self).input.at as int, pc as int, back as int, floor as int, p0, old(self).looks()),
            back <= old(self).whole@.len(),
        ensures
            r matches Err(e) ==> old(self).limit_hit(e),
            r is Ok ==> {
                &&& final(self).window()
                &&& final(self).state.stack@ == old(self).state.stack@.update(old(self).state.stack@.len() - 1, final(self).state.stack@.last())
                &&& old(self).state.stack@.last() matches Frame::Repeat { pc: p, trail: t, aux: x, .. } && final(self).state.stack@.last()
                    == (Frame::Repeat { pc: p, pos: back, trail: t, aux: x })
                &&& old(self).rep_kept(final(self))
                &&& final(self).last_used == old(self).last_used
                &&& final(self).pc == old(self).pc && final(self).pos == old(self).pos
                &&& final(self).partial == old(self).partial && final(self).state.open_look == old(self).state.open_look
                &&& final(self).looks() == old(self).looks()
                &&& final(self).settled() == old(self).settled()
                &&& final(self).frames() == old(self).frames()
                &&& final(self).core_need() == old(self).core_need()
                &&& back_counted(old(self), final(self), 1)
                &&& final(self).budget.same_limits(old(self).budget) && final(self).kept_limits(old(self))
                &&& final(self).kept_window(old(self))
                &&& final(self).credit() <= old(self).credit()
                // One match call for each give-back (#2240), but a
                // declined repeat's only for the run's first (ABI-029).
                &&& (!charged_one || !declined ==> final(self).credit() < old(self).credit() && final(self).pushed == 1
                    && final(self).budget.spec_match_calls() == old(self).budget.spec_match_calls() + 1)
                &&& (charged_one && declined ==> *final(self).budget == *old(self).budget && final(self).pushed == old(self).pushed)
                &&& (old(self).ext_ok_with(old(self).state.stack@) ==> final(self).ext_ok_with(final(self).state.stack@))
            },
    {
        hide(stack_at_floor);
        let ghost cur = *self;
        // Every give-back is charged a match call, as upstream's loop makes
        // one for each count it gives back (#2240): a run whose follower
        // fails at once still costs a call per item, so nested greedy
        // repeats stay within the match limit. A repeat upstream
        // possessifies and cg-pcre2 does not (`declined`, ABI-029) gives
        // nothing back upstream, so its run costs only the first call.
        // Only the run's first checks the depth and the heap: the frame
        // stays at the same height, so a later one would check the same
        // again.
        if !charged_one || !declined {
            self.budget.charge_match()?;
            self.pushed = 1;
        }
        if !charged_one {
            self.budget.check_depth(self.state.stack.len())?;
            self.heap_grow_resident(size_of::<Frame>())?;
        }
        let ghost h = *self;
        let ghost s1 = self.state.stack@;
        match self.state.stack.last_mut() {
            Some(Frame::Repeat { pos: end, .. }) => *end = back,
            _ => return Err(INTERNAL),
        }
        proof {
            lemma_core_parts(&h, &*self);
            lemma_pop_at_floor(self.prog, s1, self.floor, self.whole@.len() as int, self.attempt_end());
            lemma_update_at_floor(self.prog, s1, s1.len() - 1, self.state.stack@.last(), self.floor, self.whole@.len() as int, self.attempt_end());
            assert(self.state.stack@ =~= s1.update(s1.len() - 1, self.state.stack@.last()));
            assert(s1.subrange(0, s1.len() - 1) =~= s1.drop_last());
            lemma_alpha_plain(self.prog, s1);
            lemma_top_alike(self.prog, s1, self.state.stack@.last(), self.state.trail@, self.state.open_look);
            if self.partial != PartialMode::Hard {
                lemma_repeat_update(self.prog, self.whole@, self.input.at as int, s1, s1.len() - 1, self.state.stack@.last(), p0);
            }
            lemma_charged_top(s1, self.state.stack@.last());
            assert(self.state.stack@ =~= s1.update(s1.len() - 1, self.state.stack@.last()));
            if self.ext_ok_with(s1) {
                self.lemma_ext_same_rec(s1, self.state.stack@);
            }
            assert(self.frames() == cur.frames());
        }
        Ok(())
    }

    /// The tail of `Machine::greedy_keep` after the give-back, from
    /// `resumed` (the machine at `next`, at `back`): the fast path's check
    /// of the instruction there (`fails_at_once`), then the exit it takes,
    /// as `greedy_keep` ensures from `cur` (the machine `greedy_keep` began
    /// at). An exec function of its own (VS-napl), so that
    /// `greedy_keep`'s prover takes what it hands on as it is.
    #[inline(always)]
    #[verifier::spinoff_prover]
    #[allow(clippy::too_many_arguments)]
    pub(super) fn keep_tail<const CLASS: bool>(
        &mut self,
        next: usize,
        Ghost(back): Ghost<usize>,
        Ghost(pc): Ghost<u32>,
        Ghost(pos): Ghost<usize>,
        Ghost(floor): Ghost<usize>,
        Ghost(orig): Ghost<Machine<'a, 's, U>>,
        Ghost(cur): Ghost<Machine<'a, 's, U>>,
        Ghost(on): Ghost<bool>,
        Ghost(j): Ghost<nat>,
        Ghost(p0): Ghost<int>,
        Ghost(trail): Ghost<usize>,
        Ghost(onc): Ghost<bool>,
        Ghost(jc): Ghost<nat>,
    ) -> (r: Result<bool, i32>)
        requires
            next == pc + 2,
            // Where `greedy_keep` resumed (`lemma_keep_failed`'s).
            old(self).window(),
            old(self).floor <= floor && back <= old(self).whole@.len(),
            old(self).prog == orig.prog,
            old(self).stack_view().len() == cur.stack_view().len(),
            old(self).stack_view().len() > 0,
            old(self).spent(&orig) && old(self).credit() < orig.credit(),
            old(self).measure() < orig.measure(),
            old(self).credit() <= cur.credit() && old(self).frames() == cur.frames(),
            old(self).stack_view().last() matches Frame::Repeat { pc: fpc, aux: faux, .. } && fpc == pc && faux == floor,
            on ==> (cur.stack_view().last() matches Frame::Repeat { trail: t, .. } && old(self).stack_view().last() == (
            Frame::Repeat { pc: pc as u32, pos: back as usize, trail: t, aux: floor as usize })),
            old(self).whole == orig.whole && old(self).input.at == orig.input.at && old(self).partial == orig.partial,
            old(self).looks() == orig.looks(),
            orig.partial != PartialMode::Hard && wt_prog(orig.prog) ==> old(self).settled(),
            orig.covered() ==> repeat_from(old(self).prog, old(self).whole@, old(self).input.at as int, pc as int, back as int, floor as int, p0, orig.looks()),
            old(self).pc == pc + 2,
            old(self).pos == back,
            on ==> orig.backed_to(&*old(self), j + 1) && specified(*old(self).prog) && orig.state.trail@.len() <= usize::MAX,
            onc ==> back_counted(&cur, &*old(self), 1),
            onc ==> greedy_inv_c(&orig, &cur, jc, pc as int, pos as int, trail as int, floor as int),
            onc ==> floor < back < pos,
            onc ==> (cur.prog.insts@[pc + 1] != Inst::AnyNewline && cur.prog.insts@[pc + 1] != Inst::ExtGrapheme ==> give_back_spec(
                *cur.prog,
                cur.input.subject@,
                cur.prog.insts@[pc + 1],
                pos as int,
                floor as int,
            ) == Some(back as int)),
            // #1356: a `\X` give-back is the state model's (`lemma_keep_failed`'s).
            onc ==> xg_gave(&cur, pc as int, pos as int, floor as int, back as int),
            onc ==> cur.rep_kept(&*old(self)),
            onc ==> old(self).stack_view() == push_frame_opt(cur.stack_view().drop_last(), Some(Choice::Rep(pc as int, back as int, floor as int)), trail as int),
            // And for its exit there.
            old(self).cur_wt(),
            onc ==> backed_to_c(&orig, &*old(self), jc + 1) && orig.rep_undone(&*old(self)),
            onc ==> forall|e: i32| #[trigger] old(self).limit_hit(e) ==> back_none_cv(&orig, jc + 1) && orig.over(e, (jc + 1) as int),
            // VS-mark-b, part 2f: and in the run with marks.
            onc ==> back_none_m(&orig, jc + 1),
            onc ==> cur.stack_view().last() == (Frame::Repeat { pc, pos, trail, aux: floor }),
        ensures
            onc ==> (r matches Err(e) ==> cur.limit_hit(e) || (back_none_cv(&orig, jc + 1) && back_none_m(&orig, jc + 1) && orig.over(e, (jc + 1) as int))),
            r matches Ok(true) ==> final(self).spent(&orig) && final(self).measure() < orig.measure() && final(self).cur_wt(),
            r is Ok ==> final(self).credit() <= cur.credit() && final(self).frames() == cur.frames(),
            // A lookahead's charge leaves `pushed` 1 (#2197).
            r is Ok ==> final(self).pushed == old(self).pushed || final(self).pushed == 1,
            r matches Ok(true) && on ==> exists|j: nat| orig.backed_to(final(self), j),
            r matches Ok(false) ==> {
                &&& final(self).window()
                &&& final(self).floor <= floor && back <= final(self).whole@.len()
                &&& final(self).prog == orig.prog
                &&& final(self).state.stack@.len() == cur.stack_view().len()
                &&& final(self).state.stack@.len() > 0
                &&& final(self).spent(&orig) && final(self).credit() < orig.credit()
                &&& final(self).measure() < orig.measure()
                &&& (on ==> back_inv(&orig, &*final(self), j + 2))
                &&& (on ==> (cur.stack_view().last() matches Frame::Repeat { trail, .. } && final(self).state.stack@.last() == (Frame::Repeat { pc, pos: back, trail, aux: floor })))
                &&& final(self).state.stack@.last() matches Frame::Repeat { pc: fpc, aux: faux, .. } && fpc == pc && faux == floor
                &&& final(self).whole == orig.whole && final(self).input.at == orig.input.at && final(self).partial == orig.partial
                &&& final(self).looks() == orig.looks()
                &&& (orig.partial != PartialMode::Hard && wt_prog(orig.prog) ==> final(self).settled())
                &&& (orig.covered() ==> repeat_from(final(self).prog, final(self).whole@, final(self).input.at as int, pc as int, back as int, floor as int, p0, orig.looks()))
            },
            r matches Ok(true) && onc ==> backed_to_c(&orig, final(self), jc + 1) && orig.rep_undone(final(self)),
            r matches Ok(false) && onc ==> greedy_inv_c(&orig, &*final(self), jc + 2, pc as int, back as int, trail as int, floor as int)
                && final(self).state.stack@.last() == (Frame::Repeat { pc, pos: back, trail, aux: floor }),
    {
        let ghost resumed = *self;
        let failed = self.fails_at_once::<CLASS>(next)?;
        if !failed {
            proof {
                // `fails_at_once` changed nothing, so the give-back from
                // `resumed` stands as it was.
                assert(*self == resumed);
            }
            return Ok(true);
        }
        proof {
            lemma_keep_failed(&orig, &cur, &resumed, &*self, j, jc, pc as int, pos as int, trail as int, floor as int, back as int, p0, on, onc);
        }
        Ok(false)
    }
}

} // verus!
