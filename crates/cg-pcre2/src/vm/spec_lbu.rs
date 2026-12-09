//! UTF group lookbehinds in the state model (VS-lbu, #1826).
//!
//! `spec::look_g_at` runs a lookbehind of one length as a group. Outside
//! UTF mode its `LookStart` moves back by the length in units, a
//! character a unit, which is the VM's walk back. In UTF mode a
//! zero-length lookbehind (`(?<!^)ETA`) steps back nothing in either mode
//! ([`lemma_back_zero`]), and a longer one, up to `btlookn::LOOKN_MAX`
//! characters, walks back by characters as the VM does ([`behind_u`],
//! [`look_u_started`]; #1826's slice C, VS-lbu-c).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::exec::CodeUnit;
#[cfg(verus_keep_ghost)]
use super::exec::{Machine, Step, view_c};
#[cfg(verus_keep_ghost)]
use super::prog::Program;
#[cfg(verus_keep_ghost)]
use super::spec::{AttemptView, ChoiceC, Config, GroupNext, MarkKind, back_from, moved};

verus! {

/// A lookbehind of length `max` that `spec::look_g_at` runs as a group
/// in `prog`'s mode: any outside UTF mode, one of at most
/// `btlookn::LOOKN_MAX` characters in it (VS-lbu-c; the native code's
/// wide guard's bound, BT-lbu-c). Opaque, as `look_g_at` is unfolded
/// wherever a proof cases on a `LookStart` (with it open,
/// `witness::lemma_accept_v_matched` ran past its rlimit);
/// [`lemma_behind_ok`] states it.
#[verifier::opaque]
pub(crate) open spec fn behind_ok<U>(prog: Program<U>, max: u32) -> bool {
    !prog.utf || max <= crate::linear::native::btlookn::LOOKN_MAX
}

/// What [`behind_ok`] says.
pub(crate) proof fn lemma_behind_ok<U>(prog: Program<U>, max: u32)
    ensures
        behind_ok(prog, max) == (!prog.utf || max <= crate::linear::native::btlookn::LOOKN_MAX),
{
    reveal(behind_ok);
}

/// [`behind_ok`], computed.
pub(crate) fn behind_ok_x<U>(prog: &super::prog::Program<U>, max: u32) -> (r: bool)
    ensures
        r == behind_ok(*prog, max),
{
    proof {
        lemma_behind_ok(*prog, max);
    }
    !prog.utf || max <= crate::linear::native::btlookn::LOOKN_MAX
}

/// The VM's walk back of no characters (`spec::back_from`) stays where it
/// is: a zero-length lookbehind's body starts at the position in UTF
/// mode as outside it.
pub(crate) proof fn lemma_back_zero<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, pos: int)
    ensures
        back_from(prog, v, pos, 0) == (pos, 0int),
{
    reveal_with_fuel(super::spec::back_spec, 1);
}
/// [`lemma_back_zero`] as `assert::split::behind_open` reads it: the walk
/// back of no characters from `pos` ended at `pos` having stepped back
/// none. A lemma of its own, so that `behind_open`'s prover does not
/// carry `back_from`.
pub(crate) proof fn lemma_walk_zero<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, pos: int, start: int, chars: int)
    requires
        (start, chars) == back_from(prog, v, pos, 0),
    ensures
        start == pos,
        chars == 0,
{
    lemma_back_zero(prog, v, pos);
}
/// The VM's walk back of up to `max` characters from `pos` takes at most
/// `max` (VS-lbu-c, for `assert::split::behind_open`: at least `max`
/// taken, the body starts where the walk ended, with no shorter length
/// to retry).
pub(crate) proof fn lemma_walk_most<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, pos: int, start: int, chars: int, max: int)
    requires
        (start, chars) == back_from(prog, v, pos, max),
        0 <= v.floor,
        0 <= pos,
        0 <= max,
    ensures
        chars <= max,
{
    let f = if v.floor <= pos {
        v.floor
    } else {
        pos
    };
    super::spec::lemma_back_short(v.s, f, pos, 0, max, prog.compile_options & crate::options::MATCH_INVALID_UTF != 0);
}

/// A lookbehind group's start in UTF mode, of a length above zero (#1826
/// slice C, VS-lbu-c): the VM's walk back of `max` characters from the
/// position (`spec::back_from`, `assert::step_back`); with all of them
/// above the floor, a mark that holds the configuration is pushed and the
/// body starts where the walk ended; else a negative lookbehind goes on
/// past its `LookEnd` (`end`), a positive one backtracks.
/// `spec::group_step`'s `Behind` arm in UTF mode for `max > 0`; opaque,
/// as `group_step` is unfolded wherever a proof cases on a group's step.
#[verifier::opaque]
pub(crate) open spec fn behind_u<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    max: u32,
    negated: bool,
    end: int,
) -> GroupNext {
    let (start, chars) = back_from(prog, v, c.pos, max as int);
    if chars == max as int {
        GroupNext::Go(moved(c, c.pc + 1, start), stack.push(ChoiceC::Mark(c, MarkKind::Look)))
    } else if negated {
        GroupNext::Go(moved(c, end + 1, c.pos), stack)
    } else {
        GroupNext::Back(stack)
    }
}

/// [`behind_u`] where every unit from `max` before the position on is
/// below 0x80 and at least `max` units are above the floor: the walk back
/// steps over one unit a character, so the body starts `max` units back,
/// as outside UTF mode (`spec::lemma_back_ascii`): the bridge from the
/// code's run, which reads those units (BT-lbu-c).
pub(crate) proof fn lemma_behind_u_ascii<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    max: u32,
    negated: bool,
    end: int,
)
    requires
        0 <= v.floor,
        v.floor + max as int <= c.pos <= v.s.len(),
        forall|j: int| c.pos - max as int <= j < c.pos ==> (#[trigger] v.s[j]).spec_value() < 0x80,
    ensures
        behind_u(prog, v, c, stack, max, negated, end) == GroupNext::Go(
            moved(c, c.pc + 1, c.pos - max as int),
            stack.push(ChoiceC::Mark(c, MarkKind::Look)),
        ),
{
    reveal(behind_u);
    lemma_back_units(prog, v, c.pos, max as int);
}

/// The VM's walk back of `n` characters from `pos`, at least `n` units
/// above the floor and every unit of the `n` before `pos` below 0x80,
/// steps back `n` units, one a character.
pub(crate) proof fn lemma_back_units<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, pos: int, n: int)
    requires
        0 <= v.floor,
        0 <= n,
        v.floor + n <= pos <= v.s.len(),
        forall|j: int| pos - n <= j < pos ==> (#[trigger] v.s[j]).spec_value() < 0x80,
    ensures
        back_from(prog, v, pos, n) == (pos - n, n),
{
    let inv = prog.compile_options & crate::options::MATCH_INVALID_UTF != 0;
    super::spec::lemma_back_ascii(v.s, v.floor, pos, 0, n, inv);
}
/// `spec::back_char_spec` from `x` never moves forward, nor below the
/// floor `f` from at or above it.
proof fn lemma_back_char_place<U: CodeUnit>(s: Seq<U>, x: int, f: int)
    ensures
        super::spec::back_char_spec(s, x, f) <= x,
        f <= x ==> f <= super::spec::back_char_spec(s, x, f),
    decreases x - f,
{
    if x > f && 0 <= x < s.len() && s[x].spec_continuation() && U::WIDTH == cg_pcre2_syntax::Width::W8 {
        lemma_back_char_place(s, x - 1, f);
    }
}

/// The VM's walk back (`spec::back_spec`) from `p` at or past the floor
/// `f` ends between the floor and `p`.
pub(crate) proof fn lemma_back_place<U: CodeUnit>(s: Seq<U>, f: int, p: int, n: int, max: int, invalid: bool)
    requires
        f <= p,
    ensures
        f <= super::spec::back_spec(s, f, p, n, max, invalid).0 <= p,
    decreases max - n,
{
    if n < max && p > f {
        let q = super::spec::back_char_spec(s, p - 1, f);
        lemma_back_char_place(s, p - 1, f);
        if !(invalid && !(U::spec_char_at(s, q) && U::spec_step(s, q) == p)) {
            lemma_back_place(s, f, q, n + 1, max, invalid);
        }
    }
}

/// Where [`behind_u`] goes: on into the body at the walk's end, at or
/// before the place and at or past the floor (or at the place, below the
/// floor), with a mark pushed; for a negative lookbehind, on past the
/// `LookEnd` at the place with the stack as it was; for a positive one,
/// back with the stack as it was. Never stuck.
pub(crate) proof fn lemma_behind_u_places<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    max: u32,
    negated: bool,
    end: int,
)
    ensures
        behind_u(prog, v, c, stack, max, negated, end) matches GroupNext::Go(n, st) ==> (n == moved(c, c.pc + 1, n.pos)
            && st == stack.push(ChoiceC::Mark(c, MarkKind::Look)) && n.pos <= c.pos && (v.floor <= c.pos ==> v.floor
            <= n.pos) && (c.pos < v.floor ==> n.pos == c.pos)) || (negated && n == moved(c, end + 1, c.pos) && st
            == stack),
        behind_u(prog, v, c, stack, max, negated, end) matches GroupNext::Back(st) ==> !negated && st == stack,
        !(behind_u(prog, v, c, stack, max, negated, end) is Stuck),
{
    reveal(behind_u);
    let f = if v.floor <= c.pos {
        v.floor
    } else {
        c.pos
    };
    lemma_back_place(v.s, f, c.pos, 0, max as int, prog.compile_options & crate::options::MATCH_INVALID_UTF != 0);
}

/// [`behind_u`] with fewer than `max` units between the floor and the
/// position: the walk back takes fewer than `max` characters, so a
/// negative lookbehind goes on past its `LookEnd` and a positive one
/// backtracks, as outside UTF mode (BT-lbu-c, the bridge from the code's
/// run of `nonutf(p)`).
pub(crate) proof fn lemma_behind_u_short<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    stack: Seq<ChoiceC>,
    max: u32,
    negated: bool,
    end: int,
)
    requires
        0 <= v.floor <= c.pos,
        c.pos - v.floor < max as int,
    ensures
        behind_u(prog, v, c, stack, max, negated, end) == if negated {
            GroupNext::Go(moved(c, end + 1, c.pos), stack)
        } else {
            GroupNext::Back(stack)
        },
{
    reveal(behind_u);
    let inv = prog.compile_options & crate::options::MATCH_INVALID_UTF != 0;
    super::spec::lemma_back_short(v.s, v.floor, c.pos, 0, max as int, inv);
}

/// What the `LookStart` at `a.pc` of a UTF lookbehind group of length
/// `max` above zero does from `a` (VS-lbu-c), the machine's side of
/// [`behind_u`]: the VM's walk back of `max` characters
/// (`spec::back_from`, `assert::step_back`); with all of them taken it
/// opens the lookaround (`assert::look_opened`) and goes on into its body
/// where the walk ended, else it decides at once, as a body that did not
/// match. `assert::look_g_started`'s arm for it; opaque, as that is
/// revealed wherever a proof cases on a `LookStart`.
#[verifier::opaque]
pub(crate) open spec fn look_u_started<'a, 's, U: CodeUnit>(
    a: &Machine<'a, 's, U>,
    b: &Machine<'a, 's, U>,
    r: Result<Step, i32>,
    max: u32,
    negated: bool,
    end: u32,
) -> bool {
    let (start, chars) = back_from(*a.prog, view_c(a), a.pos as int, max as int);
    if chars == max as int {
        &&& r == Ok::<Step, i32>(Step::Next)
        &&& super::assert::look_opened(a, b, a.pc as int, a.pos as int)
        &&& b.pos == start
        &&& b.step_charged(a)
    } else {
        &&& b.step_charged_np(a)
        &&& super::assert::look1_kept(a, b)
        &&& r == Ok::<Step, i32>(
            if negated {
                Step::Goto((end + 1) as usize)
            } else {
                Step::Fail
            },
        )
    }
}

} // verus!
