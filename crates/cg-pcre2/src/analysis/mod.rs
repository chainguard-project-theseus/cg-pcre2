//! Analysis passes over the IR (design 4.1): PCRE's observable
//! optimizations, run by the compile pipeline after lowering and before
//! the VM compiler (`engine.rs`).
//!
//! - [`possess`]: auto-possessification, which rewrites quantifiers in the
//!   IR (#30).
//! - [`study`]: the facts `pcre2_pattern_info` reports and the driver's
//!   start-of-match optimizations use: first code unit, start bitmap,
//!   required unit, minimum length, anchoring (#29).
//! - [`literals`]: cg-pcre2's own literal facts for its prefilters: required
//!   prefixes and the longest required literal (#186).

pub mod literals;
pub(crate) mod measure;
pub mod possess;
pub mod study;

use cg_pcre2_syntax::Width;
use cg_pcre2_syntax::ir::Ir;

use crate::options::{CompileOptions, Info};
use crate::regex::CompileError;
use vstd::prelude::*;

verus! {

/// Runs every pass, in upstream's order: auto-possessification, then the
/// study; then cg-pcre2's literal facts. `info` holds the basics the pipeline
/// fills from the IR. This is the 8-bit library's analysis
/// ([`run_width`]).
pub fn run(ir: &mut Ir, options: &CompileOptions, info: &mut Info) -> (r: Result<(), CompileError>)
    requires
        old(ir).wf(),
    ensures
        final(ir).wf(),
{
    run_width(ir, options, info, Width::W8)
}

/// [`run`] for the library of `width` (design 4.9): the passes still read
/// the IR, and the width decides the rules upstream's 16- and 32-bit
/// libraries have their own of (code units, the start bitmap, classes
/// above 255). The literal facts are 8-bit code units, for the 8-bit
/// prefilters; the wide libraries get none.
pub fn run_width(
    ir: &mut Ir,
    options: &CompileOptions,
    info: &mut Info,
    width: Width,
) -> (r: Result<(), CompileError>)
    requires
        old(ir).wf(),
    ensures
        final(ir).wf(),
        final(ir).options == old(ir).options,
        old(info).all_options & crate::options::ANCHORED != 0 ==> final(info).all_options & crate::options::ANCHORED != 0,
        // The passes change no link (#1168).
        cg_pcre2_syntax::ir::tree(old(ir).nodes@) ==> cg_pcre2_syntax::ir::tree(final(ir).nodes@),
{
    passes(ir, options, info, width)?;
    if width == Width::W8 {
        literals::run(ir, options, info);
    }
    Ok(())
}

/// [`run_width`] without the literal facts, which the compiler computes
/// itself (`engine::compile`: a pattern for the linear engine leaves them
/// to its prefilter's build).
pub fn passes(
    ir: &mut Ir,
    options: &CompileOptions,
    info: &mut Info,
    width: Width,
) -> (r: Result<(), CompileError>)
    requires
        old(ir).wf(),
    ensures
        final(ir).wf(),
        final(ir).options == old(ir).options,
        old(info).all_options & crate::options::ANCHORED != 0 ==> final(info).all_options & crate::options::ANCHORED != 0,
        // The passes change no link (#1168).
        cg_pcre2_syntax::ir::tree(old(ir).nodes@) ==> cg_pcre2_syntax::ir::tree(final(ir).nodes@),
{
    let written = study::WrittenPossessive::of(ir)?;
    // Auto-possessification changes only repeats' greed
    // (`same_but_greed`), so no link: Z3 keeps `tree` from it here.
    possess::run_width(ir, options, width)?;
    study::run_width(ir, options, info, &written, width)?;
    Ok(())
}


} // verus!
