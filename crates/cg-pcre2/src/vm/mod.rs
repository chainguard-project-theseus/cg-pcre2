//! The backtracking VM (design 4.3).
//!
//! The compiler (`crate::compile`) builds a [`Program`], well formed by
//! proof (T3), `verify::verify_compiled` makes it a [`VerifiedProgram`]
//! ([`verify()`] checks a hand-built one), and the match driver
//! (`crate::driver`) runs one attempt per start position
//! (`exec::exec_attempt`; [`exec()`] and [`exec_with`] are the public
//! one-attempt entry points). All matcher memory and work is charged to a
//! [`crate::budget::Budget`].
//!
//! - [`prog`]: the instruction set and the program that holds it.
//! - [`verify`](mod@verify): the program verifier (design 6 rule 3).
//! - [`exec`](mod@exec): the backtracking interpreter.
//! - [`stack`]: the backtrack stack, the undo trail and the reusable
//!   [`MatchState`].
//! - `assert`: backreferences, atomic groups and lookaround.
//! - `recurse`: recursion, subroutine calls and conditionals.
//! - `verbs`: backtracking control verbs and `(*MARK)`.
//! - [`callout`]: callouts and their handler.
//! - `unicode`: Unicode-dependent instructions and UTF decoding (design
//!   4.6).
//! - `script_run`: script runs.
//! - [`memo`]: selective memoization.
//! - `runs`: the class run table.
//! - `spec`: the VM's functional spec (verus/theorems/VS1.md, VS2.md).
//! - `witness`: the witness invariant, a program read as an automaton
//!   (verus/theorems/SO1.md, WT1).
//! - `starts`: the start-of-match facts the gate uses, checked over the
//!   program's own automaton (verus/theorems/SO1.md).
//! - `ordered`: groups 1 and up end at or after they start, over the
//!   state model's run (verus/theorems/OV1.md, stage 4).
//! - `ucp_ascii`: where `\b` reads ASCII at every position from the
//!   attempt's start to a wall, the state model's attempt with UCP `\b`s
//!   answers as with ASCII's (verus/theorems/UB1.md, steps 3 and 4).

// Declaration order and spacing are load-bearing for Verus resource use:
// grouping these lets rustfmt reorder the mods, which pushes
// memo::in_lookbehind and exec::Machine::backtrack past verus/RLIMIT
// (see #747, #776). Leave them as they are.
pub mod exec;
pub mod prog;
pub mod stack;
pub mod verify;

pub mod callout;

mod assert;
mod recurse;
pub(crate) mod unicode;
pub(crate) mod verbs;

pub(crate) mod script_run;

pub mod memo;

mod runs;

pub(crate) mod spec;

pub use callout::{CalloutBlock, CalloutHandler};
pub use exec::{Bounds, Inspected, PartialMode, exec_with};
pub use exec::{CodeUnit, ExecFlags, Input, Outcome, exec};
pub use prog::InPlace;
pub use prog::RepeatMode;
pub use prog::{
    Anchor, Bsr, CalloutPoint, Class, ClassProp, Condition, GroupName, Inst, Look, LookKind,
    Newline, Program, PropKind, Property, Verb,
};
pub use stack::{Frame, GroupKind, MatchState, Undo};
pub use verify::{VerifiedProgram, VerifyError, VerifyReason, verify};

pub(crate) mod witness;

pub(crate) mod starts;

pub(crate) mod bt;

pub(crate) mod ordered;

pub(crate) mod ucp_ascii;

pub(crate) mod cluster;

pub(crate) mod levels;

pub(crate) mod spec_nl;

pub(crate) mod xrep;

pub(crate) mod spec_napl;

#[cfg(test)]
mod ref_model;

pub(crate) mod spec_prop;

pub(crate) mod nlrep;

pub(crate) mod spec_cset;
pub(crate) mod spec_lbu;

pub(crate) mod spec_vlb;

pub(crate) mod spec_scs;

pub(crate) mod spec_lalt;

pub(crate) mod spec_wview;

pub(crate) mod spec_csm;

pub(crate) mod spec_vlbu;

pub(crate) mod spec_refc;

pub(crate) mod spec_xg;

pub(crate) mod spec_propw;

pub(crate) mod spec_skw;

pub(crate) mod spec_csm_rv;
pub(crate) mod spec_csn;
pub(crate) mod spec_xrep_cs;
// VS-recurse-then (#2420): a scoped `(*THEN)` beside recursion.
pub(crate) mod spec_rt;
