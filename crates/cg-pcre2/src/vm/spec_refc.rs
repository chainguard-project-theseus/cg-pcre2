//! A backreference with its own case options in the state model (VS-refc,
//! #2201; proof and spec only).
//!
//! An inline `(?r)` or `(?r:` gives a caseless reference its own extra
//! options (compile/adv.rs), so it compiles to `Inst::BackrefCaseless {
//! group, extra }`, not `Backref`. The VM runs it as
//! `backref(m, group, Some(unicode::CaseOpts::from_extra(extra)))`
//! (vm/assert.rs): the options are `extra`'s alone, not the program's.
//! So the state model steps it ([`refc_end_c`]):
//!
//! - outside UTF and UCP mode (`spec::ref_fold_ok`), unit by unit through
//!   the tables' lower-case map, `spec::refi_end_c`, as the caseless
//!   `Backref` does there (the case options play no part);
//! - in either, character by character up to Unicode case folding,
//!   `spec::refu_walk` under `CaseOpts::spec_from_extra(extra)`
//!   ([`refo_end_c`]).
//!
//! [`ref_end_o`] is the step under explicit case options, the one
//! `assert::backref` ensures: with the program's own options it is
//! `spec::ref_end_k` ([`lemma_ref_end_o_k`]).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::exec::CodeUnit;
#[cfg(verus_keep_ghost)]
use super::prog::{Inst, Program};
#[cfg(verus_keep_ghost)]
use super::spec::{
    AttemptView, Config, lemma_refu_walk, ref_end_c, ref_end_k, ref_fold_ok, ref_span_c,
    refi_end_c, refu_end_c, refu_walk,
};
#[cfg(verus_keep_ghost)]
use super::unicode::CaseOpts;

verus! {

/// The backreferences with their own case options the state model covers
/// (VS-refc): `BackrefCaseless`, in any mode. (`BackrefListCaseless` is
/// not specified.)
pub(crate) open spec fn refc_inst(inst: Inst) -> bool {
    inst is BackrefCaseless
}

/// [`spec::refu_end_c`](super::spec::refu_end_c) under the case options
/// `opts` rather than the program's (VS-refc): where a caseless reference
/// to group `g` moves the position from `c` in UTF or UCP mode.
pub(crate) open spec fn refo_end_c<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    g: int,
    opts: CaseOpts,
) -> Option<int> {
    match ref_span_c(c.slots, g) {
        None => if prog.compile_options & crate::options::MATCH_UNSET_BACKREF != 0 {
            Some(c.pos)
        } else {
            None
        },
        Some((b, e)) => if 0 <= b <= e <= v.whole.len() {
            refu_walk(prog.utf, v.whole, v.s, b, e, c.pos, opts)
        } else {
            None
        },
    }
}

/// A reference's step to group `g` from `c` with the case options `case`
/// (VS-ref, VS-ref-i, VS-ref-iU, VS-refc), as `assert::backref` takes
/// them: case-sensitively without, through the tables outside UTF and
/// UCP mode, and up to Unicode case folding under them in either.
pub(crate) open spec fn ref_end_o<U: CodeUnit>(
    prog: Program<U>,
    v: AttemptView<U>,
    c: Config,
    g: int,
    case: Option<CaseOpts>,
) -> Option<int> {
    match case {
        None => ref_end_c(prog, v, c, g),
        Some(o) => if ref_fold_ok(prog) {
            refi_end_c(prog, v, c, g)
        } else {
            refo_end_c(prog, v, c, g, o)
        },
    }
}

/// Where a `BackrefCaseless { group: g, extra }` moves the position from
/// `c` (VS-refc): [`ref_end_o`] under `extra`'s case options.
pub(crate) open spec fn refc_end_c<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, g: int, extra: u32) -> Option<int> {
    ref_end_o(prog, v, c, g, Some(CaseOpts::spec_from_extra(extra)))
}

/// With the program's own case options, or none, [`ref_end_o`] is
/// `spec::ref_end_k`.
pub(crate) proof fn lemma_ref_end_o_k<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, g: int, caseless: bool)
    ensures
        ref_end_o(
            prog,
            v,
            c,
            g,
            if caseless {
                Some(CaseOpts::spec_from_extra(prog.extra_options))
            } else {
                None
            },
        ) == ref_end_k(prog, v, c, g, caseless),
{
    assert(refo_end_c(prog, v, c, g, CaseOpts::spec_from_extra(prog.extra_options)) == refu_end_c(prog, v, c, g));
}

/// A `BackrefCaseless` that goes on does not move back, and stays in the
/// window when it starts there.
pub(crate) proof fn lemma_refc_ge<U: CodeUnit>(prog: Program<U>, v: AttemptView<U>, c: Config, g: int, extra: u32)
    ensures
        refc_end_c(prog, v, c, g, extra) matches Some(e) ==> c.pos <= e && (0 <= c.pos <= v.s.len() ==> e <= v.s.len()),
{
    reveal(super::spec::literal_i_spec);
    if let Some((b, e)) = ref_span_c(c.slots, g) {
        lemma_refu_walk(prog.utf, v.whole, v.s, b, e, c.pos, CaseOpts::spec_from_extra(extra));
    }
}

/// A backreference whose step reads the program's tables' lower-case map:
/// a caseless one outside UTF and UCP mode (`spec::refi_inst`, VS-ref-i),
/// or a `BackrefCaseless` there (VS-refc).
pub(crate) open spec fn reads_lower<U>(prog: Program<U>, inst: Inst) -> bool {
    super::spec::refi_inst(prog, inst) || ref_fold_ok(prog) && inst is BackrefCaseless
}

} // verus!
