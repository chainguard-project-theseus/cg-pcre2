//! The engine behind [`Regex`](crate::Regex): the compile pipeline and the
//! match dispatch (design 4.1).
//!
//! [`compile`]: parse (which makes upstream's UTF check of the pattern,
//! after start-of-pattern items such as `(*UTF)`), lower to the IR, fill
//! the [`Info`] basics, run the analysis passes, compile the VM program,
//! check `max_pattern_compiled_length`, then verify the program (design 6
//! rule 3). Before the analysis passes rewrite the IR, an eligible
//! pattern is also lowered for the linear-time engine (`linear/`, design
//! 4.4), unless `CG_PCRE2_EXTRA_NO_LINEAR` opts out.
//!
//! [`exec`] is the dispatcher: per call, a pattern with a linear program
//! runs on the linear engine when the match options allow it
//! ([`linear::Linear::accepts`]), and on the VM through the match driver
//! (`driver.rs`) otherwise, with the literal prefilter (`prefilter.rs`)
//! when the pattern has one.
//!
//! Both are generic over the code unit (design 4.9). Only the 8-bit
//! library builds a linear program or a prefilter, so a 16- or 32-bit
//! pattern always runs on the VM (design 4.9 rule 6).

use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};

use cg_pcre2_syntax::ir::{self, Ir, LowerOptions};
use cg_pcre2_syntax::parse::{self, ParseError, ParseOptions};

use crate::analysis::literals::{self, Literals};
use crate::analysis::study::WrittenPossessive;
use crate::compile::{self, Settings};
use crate::driver::{self, PatternFacts};
use crate::linear::{self, Linear, Pending};
use crate::options::{CG_PCRE2_EXTRA_NO_LINEAR, CompileOptions, Info};
use crate::prefilter::{self, Prefilter};
use crate::regex::{CompileError, MatchError, MatchOutcome, Regex};
use crate::tables::Tables;
use crate::vm::callout::boxed;
use crate::vm::verify::vec_try_reserve_exact;
use crate::vm::{self, CodeUnit, VerifiedProgram};
use crate::{Width, codes};

use vstd::prelude::*;

verus! {

// `OnceLock` (std), opaque: a cell set once (S-s3-12). linear/mod.rs's
// cell uses it too.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
#[allow(missing_debug_implementations, unreachable_pub)]
pub struct ExOnceLock<T>(OnceLock<T>);

// `OnceLock::new`, callable: an empty cell, which no contract reads
// (verus/theorems/RQ1.md, S-r3-1).
#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification<T>[ OnceLock::<T>::new ]() -> OnceLock<T>;

// `OnceLock::get` and `OnceLock::set`, callable: the cell's value or none,
// and a first set, which no contract reads (the linear engine's one-pass
// entry flag, `Linear::native_entry`, which only picks a path;
// verus/theorems/JIT1.md, S-jit-6).
#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification<T>[ OnceLock::<T>::get ](cell: &OnceLock<T>) -> Option<&T>;
#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification<T>[ OnceLock::<T>::set ](cell: &OnceLock<T>, value: T) -> Result<(), T>;

// `OnceLock::get_or_init`, callable: the cell's value, which `f` built
// if the cell was empty; no contract reads it (the code object's
// prefilter, `Program::prefilter`, the DFA's pattern cache,
// `dfa::dfa_match`, and cg-pcre2-capi's code tables,
// `width::tables_init`; verus/theorems/CX1.md).
#[cfg(verus_keep_ghost)]
#[allow(unsafe_code)]
pub assume_specification<T, F: FnOnce() -> T>[ OnceLock::<T>::get_or_init::<F> ](cell: &OnceLock<T>, f: F) -> &T
    requires
        f.requires(()),
;

/// The compiled program a [`Regex`] runs: the verified VM program, the
/// linear engine's program if the pattern is eligible, and the facts the
/// driver needs. `Default` is a program-less pattern
/// ([`Regex::for_tests`]), which matching refuses with cg-pcre2's "not
/// implemented" code.
#[derive(Default)]
#[verifier::reject_recursive_types(U)]
// In this order: what every call reads (the gate) or a call past it
// reads first sits in the program's first lines (#1290).
#[repr(C, align(64))]
pub(crate) struct Program<U: CodeUnit = u8> {
    /// The linear-time engine's program (design 4.4); 8-bit patterns only
    /// (design 4.9 rule 6).
    linear: Option<Box<Linear>>,
    /// The required code unit's check before either engine ([`exec_in`],
    /// design 9): the profile of its first calls, then the decision
    /// ([`note_required`]). A pattern whose gate has no required unit
    /// starts decided, without the check.
    req_profile: AtomicU32,
    /// The pattern's native entry is decided after `pcre2_jit_compile`, so
    /// the C API asks the gate before reading the entry's word, which
    /// lives with the linear program ([`Regex::native_ready_at`]). Set once,
    /// by the first call that finds the entry decided.
    gate_first: AtomicBool,
    /// The facts a call of the lean routes reads (`linear::lean_dense`),
    /// decided here once from the linear engine's facts and the pattern's
    /// (`linear::fast_spec`, the type invariant), next to the gate's
    /// fields, so a call tests one word for them (#1337).
    fast: crate::linear::FastFacts,
    /// The VM answers every call the plain way (`driver::run_plain`,
    /// proto vmi-entry): see where it is computed.
    plain: bool,
    /// A partial match runs on the pattern compiled with
    /// `compile::Settings::ordered` ([`Regex::ordered`]): the pattern has
    /// a lookbehind whose branches share a variable length range, which
    /// this program may try length by length (`compile::adv::order_free`)
    /// where upstream tries one branch's lengths before the next, and the
    /// order is seen through the hitend (#2437).
    ///
    /// [`Regex::ordered`]: crate::Regex
    reorders: bool,
    /// The pattern has no callout points and no verbs, so the driver may
    /// skip start positions where a leading `\b` fails (#320), and the
    /// gate may rule out a call on its lead.
    quiet: bool,
    /// The pattern is [`quiet`](Program::quiet) and has no recursion or
    /// subroutine call, so the driver may skip start positions with a
    /// prefilter (#187, design 4.3 "Driver"). A call can loop at one
    /// position anywhere after the start of an attempt, and upstream,
    /// which checks only the required code unit, runs that attempt into
    /// `PCRE2_ERROR_RECURSELOOP` (or a limit) where the prefilter would
    /// skip it as no match (#383).
    prefilter_ok: bool,
    /// The literal facts were left out of [`Info::literals`], for the
    /// prefilter's build to make from the linear program's IR
    /// ([`Program::literals`]).
    defer_lit: bool,
    /// The start-of-match checks made before either engine runs.
    gate: driver::Gate<U>,
    vm: Option<VerifiedProgram<U>>,
    facts: PatternFacts,
    /// For each verb name ([`vm::Program::verb_names`] index), the offset
    /// of its first byte in the mark table.
    mark_offsets: Box<[usize]>,
    /// The string callouts in upstream's layout (#40).
    callout_strings: vm::callout::StringTable<U>,
    /// The prefilter, built from the literal facts on first use (so the
    /// code stays immutable and `Sync`); `None` inside when the facts give
    /// none.
    prefilter: OnceLock<Option<Box<Prefilter>>>,
    /// The driver's start-of-match facts in code units, made once here
    /// rather than on every match call (#251): the study's.
    start_opt: driver::StartOpt<U>,
    /// The start-of-match facts made from the program the VM runs
    /// (`driver::StartOpt::from_program`), each checked over it, so a
    /// search with them meets SO1 stage 3's premise by proof, and each
    /// ruling out every start the study's rule out
    /// (`driver::StartOpt::dominates`); a call takes
    /// them where the starts they skip cannot show
    /// ([`Program::start_opt_for`]). Only a full compile that a call able
    /// to take them may run makes them ([`made_facts`], [`tier_up`]).
    /// Boxed, so a program without them (most) is a word larger, not a
    /// second set of facts.
    made_opt: Option<Box<driver::StartOpt<U>>>,
    /// The lean entry's words that depend on the pattern alone
    /// (`driver::run_lean`), made here once rather than on every call.
    lean: driver::LeanWords,
}

impl<U: CodeUnit> Program<U> {
    /// The VM's compile-time `PCRE2_ANCHORED` (its program's compile
    /// options, which `driver::run_inner` reads) is in the pattern facts'
    /// `anchored`, which `PCRE2_INFO_ALLOPTIONS` gives: so the VM is anchored
    /// exactly when `facts.anchored` or the match options say so, as LE1's
    /// `linear::vm_anchored` models it. `compile` ensures it.
    pub(crate) closed spec fn anchoring_in_facts(&self) -> bool {
        self.vm matches Some(v) ==> (v.program().compile_options & crate::options::ANCHORED != 0 ==> self.facts.anchored)
    }

    /// UB1 item 5: a pattern with both a VM program and a linear engine
    /// has them over one IR (`linear::provenance::linked`): the linear
    /// engine's facts speak of the IR its check lowered, and the program
    /// has a provenance map over that IR and its newline convention, so
    /// the reach bitmap covers what the program consumes
    /// ([`lemma_vm_covers`]). [`compile`] ensures it.
    pub(crate) closed spec fn vm_linked(&self) -> bool {
        self.linear matches Some(l) ==> (self.vm matches Some(v) ==> crate::linear::provenance::linked(
            l.checked(),
            l.spec_facts(),
            v.program(),
        ))
    }

    /// [`Program::vm_linked`] where the linear engine reads a UCP `\b` as
    /// ASCII's (`linear::Facts::ascii_only`), the only patterns UB1's
    /// seam lemmas speak of ([`lemma_vm_seam`], [`lemma_vm_lead`]). Every
    /// program has it (the type invariant), a direct emit's tier-up
    /// ([`finish_kept`]) included: it keeps its copied program only for a
    /// pattern without such a `\b`.
    pub(crate) closed spec fn vm_seam_linked(&self) -> bool {
        self.linear matches Some(l) ==> (self.vm matches Some(v) ==> (l.spec_facts().ascii_only
            ==> crate::linear::provenance::linked(l.checked(), l.spec_facts(), v.program())))
    }

    /// UB1's tables (#1155): where the linear engine reads a UCP `\b` as
    /// ASCII's, the word characters below 0x80 of the tables the VM's
    /// program was compiled with are `\p{Xwd}`'s (`btview::words_xwd`), so
    /// the program with each UCP `\b` as `\b` over those same tables is
    /// `vm::ucp_ascii::ascii_bs` of it ([`lemma_vm_own_ascii_bs`]). Every
    /// program has it (the type invariant): the lowering takes a UCP `\b`
    /// as ASCII's only over tables with ASCII's word characters
    /// (`linear::lower::word_ascii`), and the program is compiled over the
    /// same tables ([`Front`], `compile::compile`); a kept program has no
    /// such `\b` ([`finish_kept`]).
    pub(crate) closed spec fn vm_words(&self) -> bool {
        self.linear matches Some(l) ==> (self.vm matches Some(v) ==> (l.spec_facts().ascii_only
            ==> crate::linear::native::words_xwd(v.program().tables)))
    }

    /// The program the VM runs, if the pattern has one.
    pub(crate) closed spec fn vm_program(&self) -> Option<vm::Program<U>> {
        match self.vm {
            Some(v) => Some(v.program()),
            None => None,
        }
    }

    /// The linear engine, if the pattern has one.
    pub(crate) closed spec fn linear_engine(&self) -> Option<Linear> {
        match self.linear {
            Some(l) => Some(*l),
            None => None,
        }
    }

    /// The gate holds for the program the VM runs: [`Compiled`]'s compile
    /// makes it with [`driver::Gate::new`] from that program
    /// (verus/theorems/SO1.md).
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        &&& (self.vm matches Some(v) ==> self.gate.sound_for(v.program()))
        &&& self.gate.lead.words_ok()
        &&& (self.vm matches Some(v) ==> self.lean.spec_for(self.facts, v.program()))
        &&& (self.made_opt matches Some(o) ==> (self.vm matches Some(v) ==> o.checked_for(v.program())))
        &&& (self.made_opt matches Some(o) ==> o.dominates(self.start_opt))
        &&& self.vm_seam_linked()
        &&& self.vm_words()
        &&& self.fast == crate::linear::fast_spec(self.linear_engine(), self.facts)
    }

    /// The start-of-match facts a call with `options` searches with: those
    /// made from the program (SO1 route B') when it has them and the call
    /// keeps the default match, depth and heap limits and does not match
    /// partially, else the study's. The made facts skip every start the
    /// study's skip and may skip more, so a call that set a limit, which
    /// counts the attempts, skips the starts upstream's skips and trips
    /// where it trips; partial matching is outside SO1 stage 3's scans.
    #[inline(always)]
    fn start_opt_for(&self, options: &crate::options::MatchOptions) -> (r: &driver::StartOpt<U>)
        ensures
            self.made_opt matches Some(o) ==> (made_usable_spec(options) ==> *r == *o),
            !made_usable_spec(options) || self.made_opt is None ==> *r == self.start_opt,
    {
        match &self.made_opt {
            Some(o) => if made_usable(options) {
                o
            } else {
                &self.start_opt
            },
            None => &self.start_opt,
        }
    }

    /// The callout points, in pattern order (empty for a program-less
    /// pattern).
    pub(crate) fn callouts(&self) -> &[vm::CalloutPoint<U>] {
        match &self.vm {
            Some(p) => p.as_program().callouts.as_slice(),
            None => &[],
        }
    }

    /// The string callout table.
    pub(crate) fn callout_strings(&self) -> &vm::callout::StringTable<U> {
        &self.callout_strings
    }

    /// The verified VM program (the driver's tests, and the backtracking
    /// JIT's cell, `Regex::jit_compile`).
    pub(crate) fn vm(&self) -> Option<&VerifiedProgram<U>> {
        self.vm.as_ref()
    }

    /// The linear engine's program, if the pattern has one.
    pub(crate) fn linear(&self) -> (r: Option<&Linear>)
        ensures
            r matches Some(l) ==> self.linear_engine() == Some(*l),
            r is None <==> self.linear_engine() is None,
    {
        match &self.linear {
            Some(l) => Some(&**l),
            None => None,
        }
    }

    /// The facts the driver needs.
    pub(crate) fn facts(&self) -> &PatternFacts {
        &self.facts
    }
}

/// Match-time memory reused across matches through [`crate::MatchState`]
/// (design 4.3: the backtrack stack lives in the match data).
#[derive(Debug, Default)]
pub(crate) struct Scratch {
    /// The VM's working memory, made by the first call that runs the VM
    /// ([`new_vm_state`]). A call the linear engine answers never touches
    /// it, so a match data made per call for such a pattern (Varnish's,
    /// HAProxy's) neither builds nor drops it, and the block it lives in
    /// stays small.
    state: Option<Box<[vm::MatchState; 1]>>,
    /// The linear engine's cache, tagged with the code it belongs to.
    linear: linear::Cache,
    /// The mark a call that the VM ended with an error leaves, as a mark
    /// table offset ([`MatchOutcome::mark`]): the last one the VM ran in
    /// the call (upstream's `nomatch_mark`, #1763). `None` after any other
    /// call ([`Scratch::clear_error_mark`]).
    error_mark: Option<usize>,
    /// Whether the VM ended the last call with an error once the call was
    /// past its argument, UTF and heap checks ([`NOT_BEGUN`]): the
    /// errors after which [`Scratch::error_mark`] is the call's mark. An
    /// error before then leaves the match data's mark as it was, as
    /// upstream's does (#1766). `false` after any other call.
    error_ran: bool,
}

impl Scratch {
    /// Bytes of VM memory currently held
    /// (`pcre2_get_match_data_heapframes_size`; the linear engine's cache
    /// is not heap frames).
    // (`get(0)`: the verified code is written in the forms Verus specifies.)
    #[allow(clippy::get_first)]
    pub(crate) fn heap_size(&self) -> usize {
        match &self.state {
            Some(b) => {
                let s: &[vm::MatchState] = &**b;
                match s.get(0) {
                    Some(state) => state.heap_size(),
                    None => 0,
                }
            },
            None => 0,
        }
    }
}

/// What a successful compile hands to [`Regex`].
#[verifier::reject_recursive_types(U)]
// The program first, so that it starts the box (#1290).
#[repr(C)]
pub(crate) struct Compiled<U: CodeUnit = u8> {
    pub(crate) program: Program<U>,
    pub(crate) info: Info,
    /// The name table in upstream's layout for the width (design 3.3):
    /// `name_entry_size` code units per entry, the group number (two
    /// big-endian bytes in the 8-bit library, one unit in the others), then
    /// the NUL-padded name; sorted by name.
    pub(crate) name_table: Box<[U]>,
    /// Every `(*MARK:name)` style name, each stored as a length unit, the
    /// name and a NUL, so a pointer to the name has the length at `[-1]` as
    /// upstream's does. [`MatchOutcome::mark`] indexes the first name unit.
    pub(crate) marks: Box<[U]>,
    /// A fast-tier compile's state ([`Tier`]); `None` for a full compile.
    pub(crate) tier: Option<Box<Tier<U>>>,
}

/// A parse error as a compile error, at its offset.
fn from_parse(e: ParseError) -> (r: CompileError)
    ensures
        r.code == e.code && r.offset == e.offset,
{
    CompileError { code: e.code, offset: e.offset }
}

fn heap_failed() -> (r: CompileError)
    ensures
        r == (CompileError { code: codes::ERROR_HEAP_FAILED, offset: 0 }),
{
    CompileError { code: codes::ERROR_HEAP_FAILED, offset: 0 }
}

/// One byte per unit of a wide pattern, a unit above 0xff as 0xff: what
/// lowering reads for error offsets in the 16- and 32-bit libraries
/// (`LowerOptions::pattern`).
pub(crate) fn widen_text<U: CodeUnit>(pattern: &[U]) -> (r: Result<Vec<u8>, CompileError>)
    ensures
        r matches Ok(t) ==> t@.len() == pattern@.len(),
        r matches Ok(t) ==> forall|i: int| 0 <= i < pattern@.len() && #[trigger] pattern@[i].spec_value() <= 0xff ==> t@[i] as u32
            == pattern@[i].spec_value(),
        compile::subset::heap_err(r),
{
    let mut text = Vec::new();
    if vec_try_reserve_exact(&mut text, pattern.len()).is_err() {
        return Err(heap_failed());
    }
    let mut i = 0;
    while i < pattern.len()
        invariant
            text@.len() == i,
            i <= pattern@.len(),
            crate::budget::spec_capacity(&text) >= pattern@.len(),
            forall|k: int| 0 <= k < i && #[trigger] pattern@[k].spec_value() <= 0xff ==> text@[k] as u32 == pattern@[k].spec_value(),
        decreases pattern@.len() - i,
    {
        let v = pattern[i].value();
        // A comparison and `as`, which Verus specifies, for `u8::try_from`.
        #[allow(clippy::cast_possible_truncation)]
        let b = if v <= 0xff { v as u8 } else { 0xff };
        crate::budget::push_within(&mut text, b);
        i += 1;
    }
    Ok(text)
}

/// The compile context's tables as bytes, which parsing and lowering read.
pub(crate) fn tables_slice(options: &CompileOptions) -> (r: Option<&[u8]>)
    ensures
        options.tables is None ==> r is None,
{
    match &options.tables {
        Some(t) => Some(t.as_slice()),
        None => None,
    }
}

/// The text lowering reads for a pattern that parsed to `ast`, its units
/// below 0x100 as they are: an option setting at node 0, from 0, is the
/// pattern's `(?i)` in it.
proof fn lemma_pre_text<U: CodeUnit>(ast: &cg_pcre2_syntax::ast::Ast, pattern: Seq<U>, text: Seq<u8>)
    requires
        (cg_pcre2_syntax::subset::ast_pre(ast) == 1) == cg_pcre2_syntax::subset::opt_pre(pattern),
        cg_pcre2_syntax::subset::ast_pre(ast) == 1 ==> ast.nodes@[0].span.start == 0,
        text.len() == pattern.len(),
        forall|i: int| 0 <= i < pattern.len() && #[trigger] pattern[i].spec_value() <= 0xff ==> text[i] as u32 == pattern[i].spec_value(),
    ensures
        cg_pcre2_syntax::subset::pre_text(ast, text),
{
    if cg_pcre2_syntax::subset::ast_pre(ast) == 1 {
        assert(pattern[2].spec_value() <= 0xff);
        assert(pattern[3].spec_value() <= 0xff);
    }
}

/// Parses `pattern` and lowers it to the IR, lowering reading the pattern
/// as [`widen_text`] gives it outside the 8-bit library. Lowering's IR is
/// well formed (`Ir::wf`).
fn parse_and_lower<U: CodeUnit>(pattern: &[U], options: &CompileOptions) -> (r: Result<
    Ir,
    CompileError,
>)
    ensures
        r matches Ok(ir) ==> ir.wf(),
        // No IR node has two parents (lowering's `tree`, #1168).
        r matches Ok(ir) ==> cg_pcre2_syntax::ir::tree(ir.nodes@),
        r matches Ok(ir) ==> cg_pcre2_syntax::ir::sets_wf(ir.nodes@),
        r matches Ok(ir) ==> (run_pattern(pattern@, options) ==> run_lowered(&ir, options)
            && cg_pcre2_syntax::subset::ir_rseq_toks(&ir) == cg_pcre2_syntax::subset::pat_otoks(pattern@, options.options)),
        run_accepted(pattern@, options) ==> compile::subset::heap_err(r),
        r matches Ok(ir) ==> (gseq_pattern(pattern@, options) ==> grun_ir(&ir, options) && cg_pcre2_syntax::subset::ir_cgtoks(&ir)
            == cg_pcre2_syntax::subset::pat_gtoks(pattern@, 0, options.options)),
        gseq_pattern(pattern@, options) && cg_pcre2_syntax::subset::seq_checks(
            options.options,
            options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR,
            options.newline,
        ) && pattern@.len() <= options.max_pattern_length ==> compile::subset::heap_err(r),
{
    let parse_options = ParseOptions {
        options: options.options,
        // cg-pcre2's own bit is not the parser's business.
        extra_options: options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR,
        parens_nest_limit: options.parens_nest_limit,
        max_pattern_length: options.max_pattern_length,
        newline: options.newline,
        bsr: options.bsr,
    };
    // The compile context's tables, which parsing and lowering read too.
    let tables = tables_slice(options);
    let ast = match parse::parse_with_tables(pattern, &parse_options, tables) {
        Ok(a) => a,
        Err(e) => return Err(from_parse(e)),
    };
    let (lowered, found) = match driver::as_bytes(pattern) {
        Some(bytes) => {
            proof {
                if run_pattern(pattern@, options) {
                    lemma_pre_text(&ast, pattern@, bytes@);
                }
            }
            lower(&ast, bytes, options, tables, U::WIDTH)
        },
        None => {
            let text = widen_text(pattern)?;
            proof {
                if run_pattern(pattern@, options) {
                    lemma_pre_text(&ast, pattern@, text@);
                }
            }
            lower(&ast, &text, options, tables, U::WIDTH)
        },
    };
    proof {
        if lowered is Ok && run_pattern(pattern@, options) {
            lemma_run_lowered(&ast, &lowered->Ok_0, pattern@, options);
        }
        if lowered is Ok && gseq_pattern(pattern@, options) {
            lemma_glow(&ast, &lowered->Ok_0, pattern@, options);
        }
    }
    match lowered {
        Ok(ir) => Ok(ir),
        Err(e) => Err(guard_first(&ast, from_parse(e), found, &options.recursion_guard)),
    }
}

/// Lowers `ast` (`ir::lower_found`), reading `text` for error
/// offsets, with where upstream finds the error (`ir::Found`).
#[inline(always)]
fn lower(
    ast: &cg_pcre2_syntax::ast::Ast,
    text: &[u8],
    options: &CompileOptions,
    tables: Option<&[u8]>,
    width: Width,
) -> (r: (Result<Ir, ParseError>, ir::Found))
    ensures
        !(r.1 is Parse) ==> r.0 is Err,
        r.0 matches Ok(ir) ==> ir.wf(),
        r.0 matches Ok(ir) ==> cg_pcre2_syntax::ir::tree(ir.nodes@),
        r.0 matches Ok(ir) ==> cg_pcre2_syntax::ir::sets_wf(ir.nodes@),
        r.0 matches Ok(ir) ==> (cg_pcre2_syntax::subset::ast_is_rseq(ast) && width == Width::W8 && cg_pcre2_syntax::subset::case_tables(ast, tables)
            && cg_pcre2_syntax::subset::pre_text(ast, text@) ==> cg_pcre2_syntax::subset::rseq_lowered(
            &ir,
            ast,
            options.newline,
            options.bsr,
        )),
        cg_pcre2_syntax::subset::ast_is_rseq(ast) && width == Width::W8 && cg_pcre2_syntax::subset::case_tables(ast, tables)
            && cg_pcre2_syntax::subset::pre_text(ast, text@) ==> cg_pcre2_syntax::subset::heap_only(r.0),
        r.0 matches Ok(ir) ==> (cg_pcre2_syntax::subset::ast_is_gseq(ast) && width == Width::W8 && cg_pcre2_syntax::subset::case_tables(ast, tables)
            && cg_pcre2_syntax::subset::gcaps_ok(ast, cg_pcre2_syntax::parse::MAX_GROUP_NUMBER as int)
            ==> cg_pcre2_syntax::subset::gseq_lowered(&ir, ast, options.newline, options.bsr)),
        cg_pcre2_syntax::subset::ast_is_gseq(ast) && width == Width::W8 && cg_pcre2_syntax::subset::case_tables(ast, tables)
            && cg_pcre2_syntax::subset::gcaps_ok(ast, cg_pcre2_syntax::parse::MAX_GROUP_NUMBER as int) ==> cg_pcre2_syntax::subset::heap_only(r.0),
{
    let lower_options = LowerOptions {
        pattern: text,
        newline: options.newline,
        bsr: options.bsr,
        max_varlookbehind: options.max_varlookbehind,
        width,
    };
    ir::lower_found(ast, &lower_options, tables)
}

/// Lowering's error `e`, after the recursion guard calls upstream makes
/// before it finds `e` (#1757). Upstream calls the guard as
/// `compile_regex()` starts: at depth 0 for the pattern, then for each
/// group at its nesting depth, in pattern order, in its compile passes
/// only. So an error found in those passes ([`ir::Found`]) comes after
/// the calls for the groups compiled before it, and a refusal among them
/// is `ERROR_PARENTHESES_STACK_CHECK` at offset 0, as the compiler's own
/// check (`compile::Compiler::check_guard`). Any other error, or no
/// guard, is `e` unchanged.
fn guard_first(
    ast: &cg_pcre2_syntax::ast::Ast,
    e: CompileError,
    found: ir::Found,
    guard: &Option<crate::options::RecursionGuard>,
) -> (r: CompileError)
    ensures
        guard is None || found is Parse || e.code == codes::ERROR_HEAP_FAILED ==> r == e,
        r == e || r == (CompileError { code: codes::ERROR_PARENTHESES_STACK_CHECK, offset: 0 }) || r == (CompileError { code: codes::ERROR_HEAP_FAILED, offset: 0 }),
{
    let g = match guard {
        Some(g) => g,
        None => return e,
    };
    if matches!(found, ir::Found::Parse) || e.code == codes::ERROR_HEAP_FAILED {
        return e;
    }
    match guard_refuses(ast, e, found, g) {
        Ok(true) => CompileError { code: codes::ERROR_PARENTHESES_STACK_CHECK, offset: 0 },
        Ok(false) => e,
        Err(h) => h,
    }
}

/// Whether guard `g` refuses a depth upstream asks it about before it
/// finds error `e` ([`guard_first`]). Upstream's guard call for a group
/// comes as the group starts, except for a conditional group whose
/// condition is a reference, which upstream checks first: that group's
/// call comes as its body starts. The calls come before the error's
/// offset for a compile-phase error, before the `\K` for a `\K` in an
/// assertion (reported at the pattern's end, found at the `\K`), and for
/// every group for an error of the real compile pass, which comes after
/// the length pass. Two groups are not upstream's one: `(?!)` with no
/// quantifier is no group (upstream parses it as `(*FAIL)`), and an
/// atomic script run is two (a script run around an atomic group, its
/// body one level deeper). A walk of the AST in pattern order with an explicit
/// stack, each node visited at most once: at most one round per node.
fn guard_refuses(
    ast: &cg_pcre2_syntax::ast::Ast,
    e: CompileError,
    found: ir::Found,
    g: &crate::options::RecursionGuard,
) -> (r: Result<bool, CompileError>)
    ensures
        r matches Err(h) ==> h == (CompileError { code: codes::ERROR_HEAP_FAILED, offset: 0 }),
{
    use cg_pcre2_syntax::ast::{Condition, GroupKind, LookDirection, NodeKind};
    if g.check(0) {
        return Ok(true);
    }
    let at_k = matches!(found, ir::Found::Compile) && e.code == codes::ERROR_BACKSLASH_K_IN_LOOKAROUND;
    let before = if matches!(found, ir::Found::Compile) && !at_k {
        e.offset
    } else {
        usize::MAX
    };
    // Each entry: a node, the depth of the groups around it, whether it
    // is inside an assertion, and whether it is a quantifier's item.
    let mut stack: Vec<(cg_pcre2_syntax::ast::NodeId, u32, bool, bool)> = Vec::new();
    compile::try_push(&mut stack, (ast.root, 0, false, false))?;
    let mut fuel = ast.nodes.len();
    while fuel > 0
        decreases fuel,
    {
        fuel -= 1;
        let (id, depth, look, quantified) = match stack.pop() {
            Some(top) => top,
            None => break,
        };
        let node = match ast.get(id) {
            Some(n) => n,
            None => continue,
        };
        match &node.kind {
            NodeKind::ResetMatchStart => {
                if at_k && look {
                    return Ok(false);
                }
            },
            NodeKind::Concat(items) | NodeKind::Alternation(items) => {
                let mut k = items.len();
                while k > 0
                    invariant
                        k <= items@.len(),
                    decreases k,
                {
                    k -= 1;
                    compile::try_push(&mut stack, (items[k], depth, look, false))?;
                }
            },
            NodeKind::Repeat(rep) => compile::try_push(&mut stack, (rep.child, depth, look, true))?,
            NodeKind::Group(group) => {
                // An empty negative lookahead with no quantifier, `(?!)`,
                // is upstream's parser's `(*FAIL)`: no group is compiled.
                // Its body is empty as the compiler reads it
                // (`Ast::empty_body`, which lowering records).
                if !quantified && matches!(
                    group.kind,
                    GroupKind::Lookaround { direction: LookDirection::Ahead, negated: true, .. }
                ) && ast.empty_body(id) {
                    continue;
                }
                let call_at = match &group.kind {
                    GroupKind::Conditional(Condition::Assertion { .. }) => node.span.start,
                    GroupKind::Conditional(_) => match ast.get(group.child) {
                        Some(body) => body.span.start,
                        None => node.span.start,
                    },
                    _ => node.span.start,
                };
                if call_at >= before {
                    return Ok(false);
                }
                let mut d = depth.saturating_add(1);
                if g.check(d) {
                    return Ok(true);
                }
                // An atomic script run is upstream's script run around an
                // atomic group: two groups, the body one deeper.
                if matches!(group.kind, GroupKind::ScriptRun { atomic: true }) {
                    d = d.saturating_add(1);
                    if g.check(d) {
                        return Ok(true);
                    }
                }
                let inside = look || matches!(group.kind, GroupKind::Lookaround { .. } | GroupKind::ScanSubstring { .. });
                // The body after the condition's assertion, which upstream
                // compiles as a group inside this one.
                compile::try_push(&mut stack, (group.child, d, inside, false))?;
                if let GroupKind::Conditional(Condition::Assertion { assertion, .. }) = &group.kind {
                    compile::try_push(&mut stack, (*assertion, d, inside, false))?;
                }
            },
            _ => {},
        }
    }
    Ok(false)
}

/// What parsing and lowering give a sequence of pieces under `options`
/// ([`run_lowered`]), of the pattern's tokens.
proof fn lemma_run_lowered<U: CodeUnit>(ast: &cg_pcre2_syntax::ast::Ast, ir: &Ir, pattern: Seq<U>, options: &CompileOptions)
    requires
        run_pattern(pattern, options),
        ir.wf(),
        cg_pcre2_syntax::subset::ast_is_rseq(ast),
        cg_pcre2_syntax::subset::ast_rseq_toks(ast) == cg_pcre2_syntax::subset::pat_otoks(pattern, options.options),
        ast.options == (cg_pcre2_syntax::ast::OptionBits {
            compile: options.options,
            extra: options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR,
        }),
        forall|k: int| 0 <= k < ast.nodes@.len() ==> (#[trigger] ast.nodes@[k]).options == (cg_pcre2_syntax::ast::OptionBits {
            compile: cg_pcre2_syntax::subset::pre_opts(pattern, options.options),
            extra: options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR,
        }),
        cg_pcre2_syntax::subset::rseq_lowered(ir, ast, options.newline, options.bsr),
    ensures
        run_lowered(ir, options),
        cg_pcre2_syntax::subset::ir_rseq_toks(ir) == cg_pcre2_syntax::subset::pat_otoks(pattern, options.options),
{
    cg_pcre2_syntax::subset::lemma_rseq_nodes(ast);
    cg_pcre2_syntax::subset::lemma_pre_options(pattern, options.options, options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR);
    let r = ast.root.spec_index() as int;
    let p = cg_pcre2_syntax::subset::ast_pre(ast);
    // A node written caselessly is no class: the AST's class items are
    // parsed without `CASELESS`.
    assert forall|k: int| 0 <= k < ir.nodes@.len() implies #[trigger] cg_pcre2_syntax::subset::case_node(ir, k) by {
        let e = cg_pcre2_syntax::subset::ir_src(ast, k);
        assert(ast.nodes@[e].options.compile == cg_pcre2_syntax::subset::pre_opts(pattern, options.options));
        if ir.nodes@[k].kind is Class {
            assert(ast.nodes@[e].kind is Class);
            if p <= e < r {
                assert(cg_pcre2_syntax::subset::ast_sitem(&ast.nodes@[e]) || cg_pcre2_syntax::subset::ast_rep_at(ast, e));
            } else if e < r {
                assert(ast.nodes@[0].kind is SetOptions);
            } else {
                assert(cg_pcre2_syntax::subset::ast_sitem(&ast.nodes@[0]));
            }
        }
    }
    if exists|k: int| 0 <= k < ir.nodes@.len() && #[trigger] ir.nodes@[k].kind is Repeat {
        let k = choose|k: int| 0 <= k < ir.nodes@.len() && #[trigger] ir.nodes@[k].kind is Repeat;
        cg_pcre2_syntax::subset::lemma_ast_rep_tok(ast, cg_pcre2_syntax::subset::ir_src(ast, k));
    }
    lemma_rlit(ast, ir, cg_pcre2_syntax::subset::pre_opts(pattern, options.options), options);
}

/// A lowered sequence's piece that is a literal written caselessly is no
/// letter ([`crate::analysis::study::bits::rlit`]): its token is the AST's,
/// and a letter written caselessly is a caseless character there.
proof fn lemma_rlit(ast: &cg_pcre2_syntax::ast::Ast, ir: &Ir, c: u32, options: &CompileOptions)
    requires
        cg_pcre2_syntax::subset::ast_is_rseq(ast),
        forall|k: int| 0 <= k < ast.nodes@.len() ==> (#[trigger] ast.nodes@[k]).options.compile == c,
        cg_pcre2_syntax::subset::rseq_lowered(ir, ast, options.newline, options.bsr),
    ensures
        crate::analysis::study::bits::rlit(ir),
{
    reveal(crate::analysis::study::bits::rlit);
    let an = ast.nodes@;
    let ts = cg_pcre2_syntax::subset::ir_rseq_toks(ir);
    let ar = ast.root.spec_index() as int;
    let s = cg_pcre2_syntax::subset::ast_pre(ast);
    // A character token of the AST's pieces is written so.
    assert forall|j: int| 0 <= j < ts.len() && #[trigger] ts[j] is Char implies !(c & crate::options::CASELESS != 0
        && cg_pcre2_syntax::subset::letter(ts[j]->Char_0)) by {
        let e = if let cg_pcre2_syntax::ast::NodeKind::Concat(items) = an[ar].kind {
            assert(cg_pcre2_syntax::subset::ast_piece(ast, items@, j + s));
            items@[j + s].spec_index() as int
        } else {
            ar
        };
        assert(0 <= e < an.len());
        assert(ts[j] == cg_pcre2_syntax::subset::nodes_tok(an, e));
        assert(an[e].options.compile == c);
    }
    let r = ir.root.spec_index() as int;
    let n = ir.nodes@;
    if let ir::NodeKind::Concat(items) = n[r].kind {
        assert forall|j: int| 0 <= j < items@.len() implies #[trigger] crate::analysis::study::bits::lit_case(
            n[items@[j].spec_index() as int],
        ) by {
            let p = items@[j].spec_index() as int;
            assert(cg_pcre2_syntax::subset::ir_piece_at(ir, p));
            assert(ts[j] == cg_pcre2_syntax::subset::node_tok(ir, p));
            assert(cg_pcre2_syntax::subset::ir_src(ast, p) < an.len());
            assert(n[p].options == an[cg_pcre2_syntax::subset::ir_src(ast, p)].options);
        }
    } else if !(n[r].kind is Empty) {
        assert(ts[0] == cg_pcre2_syntax::subset::node_tok(ir, r));
        assert(cg_pcre2_syntax::subset::ir_src(ast, r) < an.len());
        assert(n[r].options == an[cg_pcre2_syntax::subset::ir_src(ast, r)].options);
    }
}

/// A lowered pattern of alternatives and groups' literal written
/// caselessly is no letter ([`crate::analysis::study::bits::lit_all`]):
/// a letter written caselessly lowers to a caseless literal.
proof fn lemma_glit(an: Seq<cg_pcre2_syntax::ast::Node>, n: Seq<ir::Node>)
    requires
        n.len() == an.len(),
        forall|k: int| 0 <= k < n.len() ==> #[trigger] cg_pcre2_syntax::subset::glowered(an, n, k),
    ensures
        crate::analysis::study::bits::lit_all(n),
{
    reveal(crate::analysis::study::bits::lit_all);
    assert forall|k: int| 0 <= k < n.len() implies #[trigger] crate::analysis::study::bits::lit_case(n[k]) by {
        assert(cg_pcre2_syntax::subset::glowered(an, n, k));
    }
}

/// What parsing and lowering give a pattern of alternatives and groups
/// under `options` ([`grun_ir`]), of the pattern's elements. A node
/// written caselessly is no class: every node has the caller's options,
/// and a class item is parsed without `CASELESS`.
proof fn lemma_glow<U: CodeUnit>(ast: &cg_pcre2_syntax::ast::Ast, ir: &Ir, pattern: Seq<U>, options: &CompileOptions)
    requires
        gseq_pattern(pattern, options),
        ir.wf(),
        cg_pcre2_syntax::subset::ast_is_gseq(ast),
        cg_pcre2_syntax::subset::ast_gtoks(ast) == cg_pcre2_syntax::subset::pat_gtoks(pattern, 0, options.options),
        ast.options == (cg_pcre2_syntax::ast::OptionBits {
            compile: options.options,
            extra: options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR,
        }),
        forall|k: int| 0 <= k < ast.nodes@.len() ==> (#[trigger] ast.nodes@[k]).options == (cg_pcre2_syntax::ast::OptionBits {
            compile: options.options,
            extra: options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR,
        }),
        cg_pcre2_syntax::subset::gseq_lowered(ir, ast, options.newline, options.bsr),
    ensures
        grun_ir(ir, options),
        cg_pcre2_syntax::subset::ir_cgtoks(ir) == cg_pcre2_syntax::subset::pat_gtoks(pattern, 0, options.options),
{
    let r = ast.root.spec_index() as int;
    cg_pcre2_syntax::subset::lemma_gcaps_ncap(ast.nodes@, r, 0, 2);
    cg_pcre2_syntax::subset::lemma_gw_nodes(ast.nodes@, r, 0, 2);
    lemma_glit(ast.nodes@, ir.nodes@);
    assert forall|k: int| 0 <= k < ir.nodes@.len() implies #[trigger] cg_pcre2_syntax::subset::case_node(ir, k) by {
        assert(cg_pcre2_syntax::subset::glowered(ast.nodes@, ir.nodes@, k));
        assert(ast.nodes@[k].options.compile == options.options);
        if ir.nodes@[k].options.compile & crate::options::CASELESS != 0 && ir.nodes@[k].kind is Class {
            assert(cg_pcre2_syntax::subset::gnode(ast.nodes@, k));
            cg_pcre2_syntax::subset::lemma_ast_dig(&ast.nodes@[k]);
            cg_pcre2_syntax::subset::lemma_ast_not(&ast.nodes@[k]);
            match ast.nodes@[k].kind {
                cg_pcre2_syntax::ast::NodeKind::Literal(_) => {},
                cg_pcre2_syntax::ast::NodeKind::Dot => {},
                cg_pcre2_syntax::ast::NodeKind::Class(_) => {
                    assert(cg_pcre2_syntax::subset::ast_sitem(&ast.nodes@[k]));
                },
                _ => {},
            }
        }
    }
}

/// The linear engine's lowering before the analysis passes
/// (`Pending::new`, CS4).
#[inline(always)]
fn pending_of(ir: &Ir, tables: &Tables) -> (r: Option<Pending>)
    requires
        ir.wf(),
    ensures
        r matches Some(p) ==> p.ready() && p.checked() == *ir,
        r matches Some(p) ==> (p.spec_facts().ascii_only ==> crate::linear::word_ascii(tables)),
{
    Pending::new(ir, tables)
}

/// The linear engine's program after the analysis passes
/// (`Pending::finish`, CS4), which keeps `ir` and `tables` to lower the
/// `Hir` from on first use (#343).
#[inline(always)]
fn finish_linear(pending: Pending, ir: Ir, tables: Tables) -> (r: Result<Linear, Box<Ir>>)
    requires
        ir.wf(),
        cg_pcre2_syntax::ir::tree(ir.nodes@),
        pending.ready(),
    ensures
        r matches Ok(l) ==> l.checked() == pending.checked() && l.spec_facts() == pending.spec_facts() && crate::linear::reach_facts(
            &l.checked(),
            l.spec_facts(),
        ),
{
    pending.finish(ir, tables)
}

/// UB1 item 5: the VM program `p` was compiled from `ir`, the IR after
/// auto-possessification, which differs from `checked`, the one the
/// linear engine's check lowered, only in repeats' greed: a provenance
/// map over `ir` (which `compile::compile` ensures) and `ir`'s newline
/// convention.
spec fn compiled_from<U: CodeUnit>(checked: Ir, ir: Ir, p: vm::Program<U>) -> bool {
    &&& crate::analysis::possess::same_but_greed(&checked, &ir)
    &&& p.newline as u32 == ir.newline
    &&& exists|prov: Seq<int>| #[trigger] compile::prov::items_from(&ir, p.classes@, p.literals@, p.sets@, p.insts@, prov)
    &&& ir.wf()
    &&& compile::lead_compiled(&ir, p)
}

/// A linear engine whose facts speak of `checked`, and a program
/// [`compiled_from`] the IR after auto-possessification, are
/// `linear::provenance::linked`: the provenance map is one over
/// `checked` too (`compile::prov::lemma_items_greed`), and the first item
/// that is the only UCP `\b` of one is of the other
/// (`compile::lead::lemma_lead_greed`).
proof fn lemma_linked_from<U: CodeUnit>(checked: Ir, ir: Ir, f: crate::linear::Facts, p: vm::Program<U>)
    requires
        compiled_from(checked, ir, p),
        crate::linear::reach_facts(&checked, f),
        // BT-refu-wide: a verified program, so no native view's
        // backreference.
        vm::verify::wf_ranges(&p),
    ensures
        crate::linear::provenance::linked(checked, f, p),
{
    assert forall|k: int| 0 <= k < p.insts@.len() implies !(#[trigger] p.insts@[k] is BackrefWide) by {
        assert(vm::verify::inst_ok(&p, k));
    }
    let prov = choose|prov: Seq<int>| #[trigger] compile::prov::items_from(&ir, p.classes@, p.literals@, p.sets@, p.insts@, prov);
    compile::prov::lemma_items_greed(&checked, &ir, p.classes@, p.literals@, p.sets@, p.insts@, prov);
    assert(compile::prov::items_from(&checked, p.classes@, p.literals@, p.sets@, p.insts@, prov));
    if f.ascii_only && f.ascii_reach is None {
        compile::lead::lemma_lead_greed(&checked, &ir);
        compile::lemma_lead_compiled(&ir, p);
    }
}

/// UB1 item 5 (#1155): for a pattern with both a VM program and a linear
/// engine that reads a UCP `\b` as ASCII's with an `ascii_reach` bitmap,
/// the bitmap covers every ASCII unit an item or a backreference of the
/// program consumes from a position of an ASCII window
/// (`vm::ucp_ascii::reach_covers`): [`Program::vm_seam_linked`] and
/// `linear::provenance::lemma_linked_covers`.
pub(crate) proof fn lemma_vm_covers(prog: &Program<u8>, v: vm::spec::AttemptView<u8>, lo: int, hi: int)
    requires
        prog.vm_seam_linked(),
        prog.vm_program() is Some,
        prog.linear_engine() matches Some(l) && l.spec_facts().ascii_only && l.spec_facts().ascii_reach is Some,
        0 <= lo,
        crate::linear::provenance::ascii_window(v.s, lo, hi),
    ensures
        vm::ucp_ascii::reach_covers(
            prog.vm_program()->Some_0,
            v,
            prog.linear_engine()->Some_0.spec_facts().ascii_reach->Some_0,
            lo,
            hi,
        ),
{
    let l = prog.linear->Some_0;
    crate::linear::provenance::lemma_linked_covers(
        l.checked(),
        l.spec_facts(),
        prog.vm->Some_0.program(),
        v,
        l.spec_facts().ascii_reach->Some_0,
        lo,
        hi,
    );
}

/// UB1 step 4 over every program (#1155): for an `ascii_reach` pattern,
/// at every attempt where `linear::seam_at` holds (each one
/// `linear::exec`'s report rests on, `linear::agrees`), the state model's
/// attempt over the program the VM runs answers as over any `q` that is
/// it with each UCP `\b` as ASCII's (`vm::ucp_ascii::ascii_bs`).
/// S-le1-1's attempt-level equality is therefore the same contract over
/// `q`. [`Program::vm_seam_linked`] is the type invariant's.
pub(crate) proof fn lemma_vm_seam(prog: &Program<u8>, q: vm::Program<u8>, v: vm::spec::AttemptView<u8>, at: int)
    requires
        prog.vm_seam_linked(),
        prog.vm_program() is Some,
        prog.linear_engine() matches Some(l) && l.spec_facts().ascii_only && l.spec_facts().ascii_reach is Some
            && crate::linear::seam_at(&l, v.s, at),
        vm::ucp_ascii::ascii_bs(prog.vm_program()->Some_0, q),
        // VS-group: a program with no group (`linear::provenance::seam_holds`).
        vm::spec::no_group(prog.vm_program()->Some_0),
        0 <= v.floor,
        0 <= at,
    ensures
        vm::exec::answer_c(prog.vm_program()->Some_0, v, at) == vm::exec::answer_c(q, v, at),
{
    let l = prog.linear->Some_0;
    assert(vm::ucp_ascii::bytes_of(v.s, v.s));
    crate::linear::provenance::lemma_linked_seam(&l, prog.vm->Some_0.program(), q, v, v.s, at);
}

/// UB1 item 6 over every program (#1156): for a pattern whose only UCP
/// `\b` is its first item (`ascii_only` without a reach bitmap), at every
/// attempt where `linear::seam_at` holds, the state model's attempt over
/// the program the VM runs answers as over any `q` that is it with each
/// UCP `\b` as ASCII's (`vm::ucp_ascii::ascii_bs`): the program has the
/// leading shape (`vm::ucp_ascii::lead_shape`), so the run decides that
/// `\b` at the attempt's start alone. S-le1-1's attempt-level equality is
/// therefore the same contract over `q`.
pub(crate) proof fn lemma_vm_lead(prog: &Program<u8>, q: vm::Program<u8>, v: vm::spec::AttemptView<u8>, at: int)
    requires
        prog.vm_seam_linked(),
        prog.vm_program() is Some,
        prog.linear_engine() matches Some(l) && l.spec_facts().ascii_only && l.spec_facts().ascii_reach is None
            && crate::linear::seam_at(&l, v.s, at),
        vm::ucp_ascii::ascii_bs(prog.vm_program()->Some_0, q),
        // VS-group: a program with no group (`linear::provenance::seam_holds`).
        vm::spec::no_group(prog.vm_program()->Some_0),
        0 <= v.floor,
        0 <= at <= v.s.len(),
    ensures
        vm::exec::answer_c(prog.vm_program()->Some_0, v, at) == vm::exec::answer_c(q, v, at),
{
    let l = prog.linear->Some_0;
    assert(vm::ucp_ascii::bytes_of(v.s, v.s));
    crate::linear::provenance::lemma_linked_lead(&l, prog.vm->Some_0.program(), q, v, v.s, at);
}

/// UB1's tables (#1155): for a pattern with both a VM program and a
/// linear engine that reads a UCP `\b` as ASCII's, the program with each
/// UCP `\b` as `\b` over the program's own tables, the ones the compile
/// was given, is `vm::ucp_ascii::ascii_bs` of it, a `\b` of the
/// program's own beside a UCP one or not: the `q` [`lemma_vm_seam`] and
/// [`lemma_vm_lead`] speak of exists over the compile's tables.
/// [`Program::vm_words`] is the type invariant's.
pub(crate) proof fn lemma_vm_own_ascii_bs<U: CodeUnit>(prog: &Program<U>, q: vm::Program<U>)
    requires
        prog.vm_words(),
        prog.vm_program() is Some,
        prog.linear_engine() matches Some(l) && l.spec_facts().ascii_only,
        q.tables == prog.vm_program()->Some_0.tables,
        q.insts@.len() == prog.vm_program()->Some_0.insts@.len(),
        forall|k: int|
            0 <= k < q.insts@.len() ==> #[trigger] vm::ucp_ascii::ascii_inst(prog.vm_program()->Some_0.insts@[k], q.insts@[k]),
        q == (vm::Program { insts: q.insts, ..prog.vm_program()->Some_0 }),
    ensures
        vm::ucp_ascii::ascii_bs(prog.vm_program()->Some_0, q),
{
    vm::ucp_ascii::lemma_own_ascii_bs(prog.vm->Some_0.program(), q);
}

/// A call with `options` can take the start-of-match facts made from the
/// program ([`Program::start_opt_for`]): its match, depth and heap limits
/// are the defaults and it does not match partially.
spec fn made_usable_spec(options: &crate::options::MatchOptions) -> bool {
    &&& options.limits.match_limit == crate::defaults::MATCH_LIMIT
    &&& options.limits.depth_limit == crate::defaults::DEPTH_LIMIT
    &&& options.limits.heap_limit == crate::defaults::HEAP_LIMIT
    &&& options.options & (crate::options::PARTIAL_HARD | crate::options::PARTIAL_SOFT) == 0
}

/// [`made_usable_spec`].
#[inline(always)]
fn made_usable(options: &crate::options::MatchOptions) -> (r: bool)
    ensures
        r == made_usable_spec(options),
{
    options.limits.match_limit == crate::defaults::MATCH_LIMIT && options.limits.depth_limit
        == crate::defaults::DEPTH_LIMIT && options.limits.heap_limit == crate::defaults::HEAP_LIMIT
        && options.options & (crate::options::PARTIAL_HARD | crate::options::PARTIAL_SOFT) == 0
}

/// An empty prefilter cell, over `OnceLock::new`'s contract (S-r3-1).
#[inline(always)]
fn empty_prefilter() -> OnceLock<Option<Box<Prefilter>>> {
    OnceLock::new()
}

/// The pattern's leading literal run, as a lead (`driver::Lead`): the
/// literal and caseless-literal items at the head of its top-level
/// sequence, up to `driver::LEAD_MAX`, skipping zero-width anchors, empty
/// items and lookbehinds whose body is a literal run, and ending at
/// anything else. Nothing before or in the run can backtrack, so the
/// attempt a lead skips fails inside the run or its lookbehinds.
fn lead_of(ir: &Ir) -> (r: driver::Lead)
    ensures
        ir.wf() && cg_pcre2_syntax::subset::ir_is_rseq(ir) ==> crate::direct::run_lead(
            crate::direct::lead_chars(cg_pcre2_syntax::subset::ir_rseq_toks(ir)),
            r,
        ),
        ir.wf() && cg_pcre2_syntax::subset::ir_is_cgseq(ir) && anc_ends(cg_pcre2_syntax::subset::ir_cgtoks(ir))
            ==> crate::direct::run_lead(crate::direct::grp_common::glead_chars(cg_pcre2_syntax::subset::ir_cgtoks(ir)), r),
        r.len != 0 && crate::analysis::study::plain_ir(ir) ==> crate::analysis::study::root_lit(ir) || root_anc(ir),
{
    let ghost rseq = ir.wf() && cg_pcre2_syntax::subset::ir_is_rseq(ir);
    let ghost cg = ir.wf() && cg_pcre2_syntax::subset::ir_is_cgseq(ir) && anc_ends(cg_pcre2_syntax::subset::ir_cgtoks(ir));
    let ghost run = rseq || cg;
    let ghost off = lead_from(ir);
    let ghost end = lead_to(ir);
    let ghost ks = lead_toks(ir);
    proof {
        if rseq {
            lemma_lead_rseq(ir);
        }
        if cg {
            lemma_lead_cg(ir);
        }
    }
    lead_of_run(ir, Ghost(run), Ghost(off), Ghost(end), Ghost(ks))
}

/// The anchors among the elements `ts` of a pattern stand first or last,
/// as a pattern's `^` and `$` do.
pub(crate) open spec fn anc_ends(ts: Seq<cg_pcre2_syntax::subset::GTok>) -> bool {
    forall|t: int| 0 <= t < ts.len() && (#[trigger] ts[t]) is A ==> t == 0 || t == ts.len() - 1
}

/// The items of the root of `ir` if it is a `Concat`, else none.
spec fn root_items(ir: &Ir) -> Seq<ir::NodeId> {
    match ir.nodes@[ir.root.spec_index() as int].kind {
        ir::NodeKind::Concat(items) => items@,
        _ => Seq::empty(),
    }
}

/// Where the items of a root `Concat` that a lead reads start: past a
/// leading anchor.
spec fn lead_from(ir: &Ir) -> int {
    let items = root_items(ir);
    if items.len() > 0 && ir.nodes@[items[0].spec_index() as int].kind is Assertion {
        1
    } else {
        0
    }
}

/// Where the items of a root `Concat` that a lead reads end: before a
/// trailing anchor.
spec fn lead_to(ir: &Ir) -> int {
    let items = root_items(ir);
    if items.len() > lead_from(ir) && ir.nodes@[items[items.len() - 1].spec_index() as int].kind is Assertion {
        items.len() - 1
    } else {
        items.len() as int
    }
}

/// The tokens [`lead_of`] reads: a root `Concat`'s items from
/// [`lead_from`] to [`lead_to`]; none of an empty or anchor root; any
/// other root's own.
spec fn lead_toks(ir: &Ir) -> Seq<cg_pcre2_syntax::subset::Tok> {
    let rt = ir.root.spec_index() as int;
    let items = root_items(ir);
    if ir.nodes@[rt].kind is Concat {
        Seq::new(
            (lead_to(ir) - lead_from(ir)) as nat,
            |j: int| cg_pcre2_syntax::subset::node_tok(ir, items[j + lead_from(ir)].spec_index() as int),
        )
    } else if ir.nodes@[rt].kind is Empty || ir.nodes@[rt].kind is Assertion {
        Seq::empty()
    } else {
        seq![cg_pcre2_syntax::subset::node_tok(ir, rt)]
    }
}

/// Node `k` of `ir` is an anchor.
spec fn lead_anc(ir: &Ir, k: int) -> bool {
    0 <= k < ir.nodes@.len() && ir.nodes@[k].kind is Assertion
}

/// [`lead_of_run`] reads the tokens `ks` from the root of `ir`: a root
/// `Concat`'s items `off` to `end`, each one [`lead_ok`] says, the others
/// anchors; nothing of an empty or anchor root; any other root's own
/// token, [`lead_ok`] too.
spec fn lead_req(ir: &Ir, off: int, end: int, ks: Seq<cg_pcre2_syntax::subset::Tok>) -> bool {
    let rt = ir.root.spec_index() as int;
    &&& 0 <= rt < ir.nodes@.len()
    &&& (ir.nodes@[rt].kind matches ir::NodeKind::Concat(items) ==> {
        &&& 0 <= off <= end <= items@.len()
        &&& ks.len() == end - off
        &&& forall|j: int| 0 <= j < ks.len() ==> #[trigger] ks[j] == cg_pcre2_syntax::subset::node_tok(
            ir,
            items@[j + off].spec_index() as int,
        ) && lead_ok(ir, items@[j + off].spec_index() as int)
        &&& forall|j: int| 0 <= j < items@.len() && !(off <= j < end) ==> lead_anc(ir, (#[trigger] items@[j]).spec_index() as int)
    })
    &&& (ir.nodes@[rt].kind is Empty || ir.nodes@[rt].kind is Assertion ==> ks.len() == 0)
    &&& (!(ir.nodes@[rt].kind is Concat) && !(ir.nodes@[rt].kind is Empty) && !(ir.nodes@[rt].kind is Assertion) ==> ks == seq![
        cg_pcre2_syntax::subset::node_tok(ir, rt),
    ] && lead_ok(ir, rt))
}

/// Of a sequence, [`lead_toks`] are its pieces' and [`lead_req`] holds.
proof fn lemma_lead_rseq(ir: &Ir)
    requires
        cg_pcre2_syntax::subset::ir_is_rseq(ir),
    ensures
        lead_req(ir, lead_from(ir), lead_to(ir), lead_toks(ir)),
        lead_toks(ir) == cg_pcre2_syntax::subset::ir_rseq_toks(ir),
{
    let rt = ir.root.spec_index() as int;
    if let ir::NodeKind::Concat(items) = &ir.nodes@[rt].kind {
        assert forall|j: int| 0 <= j < items@.len() implies lead_ok(ir, (#[trigger] items@[j]).spec_index() as int) by {
            lemma_lead_piece(ir, items@[j].spec_index() as int);
        }
        assert(lead_from(ir) == 0);
        assert(lead_to(ir) == items@.len());
        assert(lead_toks(ir) =~= cg_pcre2_syntax::subset::ir_rseq_toks(ir));
    } else if !(ir.nodes@[rt].kind is Empty) {
        lemma_lead_piece(ir, rt);
        assert(lead_toks(ir) =~= cg_pcre2_syntax::subset::ir_rseq_toks(ir));
    } else {
        assert(lead_toks(ir) =~= cg_pcre2_syntax::subset::ir_rseq_toks(ir));
    }
}

/// The token an element of a pattern gives a lead: a piece's own, any
/// other element one no lead continues.
spec fn gel_tok(e: cg_pcre2_syntax::subset::GTok) -> cg_pcre2_syntax::subset::Tok {
    match e {
        cg_pcre2_syntax::subset::GTok::P(t) => t,
        _ => cg_pcre2_syntax::subset::Tok::Other,
    }
}

/// The token `t` continues a lead: a character, caseless or not.
spec fn lead_tok(t: cg_pcre2_syntax::subset::Tok) -> bool {
    t is Char || t is CharI
}

/// Node `k` of `ir`, a piece of a pattern of alternatives and groups,
/// as a lead reads its elements ([`cigt`]): an anchor alone, or a node
/// [`lead_ok`] says, its elements neither starting nor ending with an
/// anchor, a character's its one token, anything else's first no
/// character.
///
/// [`cigt`]: cg_pcre2_syntax::subset::cigt
spec fn cg_item(ir: &Ir, k: int) -> bool {
    let e = cg_pcre2_syntax::subset::cigt(ir.nodes@, k, 0);
    let t = cg_pcre2_syntax::subset::node_tok(ir, k);
    &&& 0 <= k < ir.nodes@.len()
    &&& e.len() >= 1
    &&& (ir.nodes@[k].kind is Assertion) == (e[0] is A)
    &&& ir.nodes@[k].kind is Assertion ==> e.len() == 1
    &&& !(ir.nodes@[k].kind is Assertion) ==> {
        &&& lead_ok(ir, k)
        &&& !(e[e.len() - 1] is A)
        &&& lead_tok(t) ==> e == seq![cg_pcre2_syntax::subset::GTok::P(t)]
        &&& !lead_tok(t) ==> !lead_tok(gel_tok(e[0]))
    }
}

/// A piece of a pattern of alternatives and groups (class 0,
/// [`cigw`]) is one [`cg_item`] says.
///
/// [`cigw`]: cg_pcre2_syntax::subset::cigw
proof fn lemma_cg_item(ir: &Ir, k: int, lo: int)
    requires
        cg_pcre2_syntax::subset::cigw(ir.nodes@, k, lo, 0),
    ensures
        cg_item(ir, k),
{
    let n = ir.nodes@;
    let e = cg_pcre2_syntax::subset::cigt(n, k, 0);
    cg_pcre2_syntax::subset::lemma_ntok(n[k]);
    cg_pcre2_syntax::subset::lemma_ir_dig(&n[k]);
    if n[k].kind is Group || n[k].kind is Capture {
        assert(cg_pcre2_syntax::subset::igch(n[k].kind) == k - 1);
        assert(e[0] is Open);
        assert(e[e.len() - 1] is Close);
    } else if n[k].kind is Repeat {
        if cg_pcre2_syntax::subset::igopt_at(n, k) {
            assert(cg_pcre2_syntax::subset::cigw(n, k - 1, lo, 0));
            assert(cg_pcre2_syntax::subset::igch(n[k - 1].kind) == k - 2);
            assert(cg_pcre2_syntax::subset::igrp(n, k));
            assert(e[0] is Open);
            assert(e[e.len() - 1] is Close);
        } else {
            assert(cg_pcre2_syntax::subset::inodes_rep_at(n, k));
            cg_pcre2_syntax::subset::lemma_ir_dig(&n[k - 1]);
            assert(!(n[k - 1].kind is Group));
            assert(e == seq![cg_pcre2_syntax::subset::GTok::P(cg_pcre2_syntax::subset::inode_tok(n, k))]);
        }
    } else if n[k].kind is Assertion {
        assert(e.len() == 1);
    } else {
        assert(cg_pcre2_syntax::subset::ir_gitem(&n[k]));
        assert(e == seq![cg_pcre2_syntax::subset::GTok::P(cg_pcre2_syntax::subset::inode_tok(n, k))]);
        if !cg_pcre2_syntax::subset::ir_dig(&n[k]) {
            lemma_lead_piece(ir, k);
        }
    }
}

/// The lead of a pattern of alternatives and groups whose anchors stand
/// first or last: [`lead_req`] holds of its tokens ([`lead_toks`]), and
/// their lead is its elements' ([`glead_chars`]).
///
/// [`glead_chars`]: crate::direct::grp_common::glead_chars
proof fn lemma_lead_cg(ir: &Ir)
    requires
        cg_pcre2_syntax::subset::ir_is_cgseq(ir),
        anc_ends(cg_pcre2_syntax::subset::ir_cgtoks(ir)),
    ensures
        lead_req(ir, lead_from(ir), lead_to(ir), lead_toks(ir)),
        crate::direct::grp_common::glead_chars(cg_pcre2_syntax::subset::ir_cgtoks(ir)) == crate::direct::lead_chars(lead_toks(ir)),
{
    let n = ir.nodes@;
    let r = ir.root.spec_index() as int;
    let ts = cg_pcre2_syntax::subset::ir_cgtoks(ir);
    let ks = lead_toks(ir);
    if n[r].kind is Concat {
        lemma_lead_cat(ir);
    } else {
        assert(ks == seq![cg_pcre2_syntax::subset::node_tok(ir, r)] || ks.len() == 0);
        if n[r].kind is Alternation {
            lemma_cg_alt(ir);
            assert(lead_ok(ir, r));
            assert(!crate::direct::lead_at(ks, 0));
            assert(crate::direct::lead_chars(ks) =~= Seq::empty());
        } else {
            assert(cg_pcre2_syntax::subset::cigw(n, r, 0, 1));
            assert(cg_pcre2_syntax::subset::cigw(n, r, 0, 0));
            assert(ts == cg_pcre2_syntax::subset::cigt(n, r, 1));
            assert(ts == cg_pcre2_syntax::subset::cigt(n, r, 0));
            lemma_cg_item(ir, r, 0);
            let gf = crate::direct::grp_common::gflat(ts);
            if n[r].kind is Assertion {
                assert(gf.len() == 0);
                assert(crate::direct::lead_chars(gf) =~= Seq::empty());
                assert(crate::direct::lead_chars(ks) =~= Seq::empty());
            } else if lead_tok(cg_pcre2_syntax::subset::node_tok(ir, r)) {
                assert(!crate::direct::grp_common::top_bar(ts, ts.len() as int));
                assert(gf =~= ks);
            } else {
                assert(!crate::direct::lead_at(ks, 0));
                assert(crate::direct::lead_chars(ks) =~= Seq::empty());
                assert(gf.len() >= 1);
                assert(!crate::direct::lead_at(gf, 0));
                assert(crate::direct::lead_chars(gf) =~= Seq::empty());
            }
        }
    }
}

/// A root `Alternation` puts an `|` outside every group.
proof fn lemma_cg_alt(ir: &Ir)
    requires
        cg_pcre2_syntax::subset::ir_is_cgseq(ir),
        ir.nodes@[ir.root.spec_index() as int].kind is Alternation,
    ensures
        crate::direct::grp_common::top_bar(
            cg_pcre2_syntax::subset::ir_cgtoks(ir),
            cg_pcre2_syntax::subset::ir_cgtoks(ir).len() as int,
        ),
{
    let n = ir.nodes@;
    let r = ir.root.spec_index() as int;
    let bs = n[r].kind->Alternation_0@;
    let ts = cg_pcre2_syntax::subset::ir_cgtoks(ir);
    assert(bs.len() >= 2);
    assert(ts == cg_pcre2_syntax::subset::cigts(n, bs, r, 1));
    let d = bs.drop_last();
    let a = cg_pcre2_syntax::subset::cigts(n, d, r, 1);
    let x = bs.last().spec_index() as int;
    let rest = if x < r {
        cg_pcre2_syntax::subset::cigt(n, x, 1)
    } else {
        Seq::empty()
    };
    let b = seq![cg_pcre2_syntax::subset::GTok::Bar] + rest;
    assert(ts =~= a + b);
    lemma_cigts_bal(n, d, r, 1);
    lemma_gdepth_cat(a, b, a.len() as int);
    assert(ts[a.len() as int] is Bar);
    assert(crate::direct::grp_common::gdepth(ts, a.len() as int) == 0);
}

/// The items of a root `Concat` of a pattern of alternatives and groups:
/// two or more, each a piece ([`cg_item`]) below the root, their elements
/// the pattern's one after another.
proof fn lemma_cat_items(ir: &Ir)
    requires
        cg_pcre2_syntax::subset::ir_is_cgseq(ir),
        ir.nodes@[ir.root.spec_index() as int].kind is Concat,
    ensures
        root_items(ir).len() >= 2,
        cg_pcre2_syntax::subset::ir_cgtoks(ir) == cg_pcre2_syntax::subset::cigts(ir.nodes@, root_items(ir), ir.root.spec_index() as int, 0),
        forall|j: int| 0 <= j < root_items(ir).len() ==> (#[trigger] root_items(ir)[j]).spec_index() < ir.root.spec_index() && cg_item(
            ir,
            root_items(ir)[j].spec_index() as int,
        ),
{
    let n = ir.nodes@;
    let r = ir.root.spec_index() as int;
    let items = root_items(ir);
    assert(cg_pcre2_syntax::subset::cigws(n, items, 0, r, 0));
    cg_pcre2_syntax::subset::lemma_cigws_each(n, items, 0, r, 0);
    assert forall|j: int| 0 <= j < items.len() implies (#[trigger] items[j]).spec_index() < r && cg_item(
        ir,
        items[j].spec_index() as int,
    ) by {
        lemma_cg_item(ir, items[j].spec_index() as int, cg_pcre2_syntax::subset::igmid(items.subrange(0, j), 0));
    }
}

/// The elements of a root `Concat` around its item `j`: those of the items
/// before it, at least one each, its own, and those of the items after
/// it, at least one each.
proof fn lemma_cat_at(ir: &Ir, j: int)
    requires
        cg_pcre2_syntax::subset::ir_is_cgseq(ir),
        ir.nodes@[ir.root.spec_index() as int].kind is Concat,
        0 <= j < root_items(ir).len(),
    ensures
        ({
            let n = ir.nodes@;
            let r = ir.root.spec_index() as int;
            let items = root_items(ir);
            let pre = cg_pcre2_syntax::subset::cigts(n, items.subrange(0, j), r, 0);
            let post = cg_pcre2_syntax::subset::cigts(n, items.subrange(j + 1, items.len() as int), r, 0);
            &&& cg_pcre2_syntax::subset::ir_cgtoks(ir) == pre + cg_pcre2_syntax::subset::cigt(n, items[j].spec_index() as int, 0) + post
            &&& pre.len() >= j
            &&& post.len() >= items.len() - j - 1
            &&& j == 0 ==> pre.len() == 0
            &&& j == items.len() - 1 ==> post.len() == 0
        }),
{
    let n = ir.nodes@;
    let r = ir.root.spec_index() as int;
    let items = root_items(ir);
    lemma_cat_items(ir);
    lemma_cigts_split(n, items, r, j);
    let s = items.subrange(j, items.len() as int);
    lemma_cigts_split(n, s, r, 1);
    assert(s.subrange(0, 1)[0] == items[j]);
    lemma_cigts_one(n, s.subrange(0, 1), r);
    assert(s.subrange(1, s.len() as int) =~= items.subrange(j + 1, items.len() as int));
    lemma_cigts_len(n, items.subrange(0, j), r);
    lemma_cigts_len(n, items.subrange(j + 1, items.len() as int), r);
    assert(cg_pcre2_syntax::subset::ir_cgtoks(ir) =~= cg_pcre2_syntax::subset::cigts(n, items.subrange(0, j), r, 0)
        + cg_pcre2_syntax::subset::cigt(n, items[j].spec_index() as int, 0) + cg_pcre2_syntax::subset::cigts(
        n,
        items.subrange(j + 1, items.len() as int),
        r,
        0,
    ));
    if j == 0 {
        assert(items.subrange(0, j).len() == 0);
    }
    if j == items.len() - 1 {
        assert(items.subrange(j + 1, items.len() as int).len() == 0);
    }
}

/// No item of a root `Concat` but the first and the last is an anchor,
/// its anchors standing first or last among its elements.
proof fn lemma_cat_mid(ir: &Ir)
    requires
        cg_pcre2_syntax::subset::ir_is_cgseq(ir),
        ir.nodes@[ir.root.spec_index() as int].kind is Concat,
        anc_ends(cg_pcre2_syntax::subset::ir_cgtoks(ir)),
    ensures
        forall|j: int| 0 < j < root_items(ir).len() - 1 ==> !(ir.nodes@[(#[trigger] root_items(ir)[j]).spec_index() as int].kind is Assertion),
{
    let items = root_items(ir);
    let ts = cg_pcre2_syntax::subset::ir_cgtoks(ir);
    lemma_cat_items(ir);
    assert forall|j: int| 0 < j < items.len() - 1 implies !(ir.nodes@[(#[trigger] items[j]).spec_index() as int].kind is Assertion) by {
        if ir.nodes@[items[j].spec_index() as int].kind is Assertion {
            lemma_cat_at(ir, j);
            let pre = cg_pcre2_syntax::subset::cigts(ir.nodes@, items.subrange(0, j), ir.root.spec_index() as int, 0);
            assert(ts[pre.len() as int] is A);
        }
    }
}

/// The lead of a pattern of alternatives and groups whose root is a
/// `Concat`, its anchors first or last: [`lemma_lead_cg`]'s.
#[verifier::spinoff_prover]
proof fn lemma_lead_cat(ir: &Ir)
    requires
        cg_pcre2_syntax::subset::ir_is_cgseq(ir),
        ir.nodes@[ir.root.spec_index() as int].kind is Concat,
        anc_ends(cg_pcre2_syntax::subset::ir_cgtoks(ir)),
    ensures
        lead_req(ir, lead_from(ir), lead_to(ir), lead_toks(ir)),
        crate::direct::grp_common::glead_chars(cg_pcre2_syntax::subset::ir_cgtoks(ir)) == crate::direct::lead_chars(lead_toks(ir)),
{
    let n = ir.nodes@;
    let r = ir.root.spec_index() as int;
    let ts = cg_pcre2_syntax::subset::ir_cgtoks(ir);
    lemma_cat_span(ir);
    lemma_cat_lead(ir);
    lemma_cat_items(ir);
    lemma_cigts_bal(n, root_items(ir), r, 0);
    lemma_gnest_top(ts);
}

/// The items of a root `Concat` that a lead reads, from [`lead_from`] to
/// [`lead_to`], are no anchors, and [`lead_req`] holds of them.
proof fn lemma_cat_span(ir: &Ir)
    requires
        cg_pcre2_syntax::subset::ir_is_cgseq(ir),
        ir.nodes@[ir.root.spec_index() as int].kind is Concat,
        anc_ends(cg_pcre2_syntax::subset::ir_cgtoks(ir)),
    ensures
        root_items(ir).len() >= 2,
        0 <= lead_from(ir) <= 1,
        lead_to(ir) == root_items(ir).len() || lead_to(ir) == root_items(ir).len() - 1,
        forall|j: int| lead_from(ir) <= j < lead_to(ir) ==> !(ir.nodes@[(#[trigger] root_items(ir)[j]).spec_index() as int].kind is Assertion),
        lead_req(ir, lead_from(ir), lead_to(ir), lead_toks(ir)),
{
    let n = ir.nodes@;
    let items = root_items(ir);
    let nn = items.len() as int;
    let off = lead_from(ir);
    let end = lead_to(ir);
    let ks = lead_toks(ir);
    lemma_cat_items(ir);
    lemma_cat_mid(ir);
    assert forall|j: int| off <= j < end implies !(n[(#[trigger] items[j]).spec_index() as int].kind is Assertion) by {
        if 0 < j < nn - 1 {
            assert(!(n[items[j].spec_index() as int].kind is Assertion));
        }
    }
    assert(lead_req(ir, off, end, ks)) by {
        assert forall|j: int| 0 <= j < ks.len() implies #[trigger] ks[j] == cg_pcre2_syntax::subset::node_tok(
            ir,
            items[j + off].spec_index() as int,
        ) && lead_ok(ir, items[j + off].spec_index() as int) by {
            assert(off <= j + off < end);
        }
    }
}

/// Where a lead reads the elements of a root `Concat`: past its first
/// item's if an anchor, up to its last item's if an anchor.
proof fn lemma_cat_ends(ir: &Ir)
    requires
        cg_pcre2_syntax::subset::ir_is_cgseq(ir),
        ir.nodes@[ir.root.spec_index() as int].kind is Concat,
    ensures
        cg_pcre2_syntax::subset::ir_cgtoks(ir).len() >= root_items(ir).len(),
        crate::direct::grp_common::lead_off(cg_pcre2_syntax::subset::ir_cgtoks(ir)) == lead_from(ir),
        crate::direct::grp_common::lead_len_of(cg_pcre2_syntax::subset::ir_cgtoks(ir)) == cg_pcre2_syntax::subset::ir_cgtoks(ir).len()
            - lead_from(ir) - if lead_to(ir) < root_items(ir).len() {
            1int
        } else {
            0int
        },
{
    let n = ir.nodes@;
    let items = root_items(ir);
    let nn = items.len() as int;
    let ts = cg_pcre2_syntax::subset::ir_cgtoks(ir);
    lemma_cat_items(ir);
    lemma_cat_at(ir, 0);
    let e0 = cg_pcre2_syntax::subset::cigt(n, items[0].spec_index() as int, 0);
    assert(ts[0] == e0[0]);
    lemma_cat_at(ir, nn - 1);
    let el = cg_pcre2_syntax::subset::cigt(n, items[nn - 1].spec_index() as int, 0);
    assert(ts.last() == el[el.len() - 1]);
}

/// The first `q` elements of a root `Concat` whose first `q` items are
/// one element each are those elements; then the next item's elements, or
/// none.
proof fn lemma_cat_pre(ir: &Ir, q: int)
    requires
        cg_pcre2_syntax::subset::ir_is_cgseq(ir),
        ir.nodes@[ir.root.spec_index() as int].kind is Concat,
        0 <= q <= root_items(ir).len(),
        forall|j: int| 0 <= j < q ==> cg_pcre2_syntax::subset::cigt(ir.nodes@, (#[trigger] root_items(ir)[j]).spec_index() as int, 0).len() == 1,
    ensures
        forall|j: int| 0 <= j < q ==> cg_pcre2_syntax::subset::ir_cgtoks(ir)[j] == cg_pcre2_syntax::subset::cigt(
            ir.nodes@,
            (#[trigger] root_items(ir)[j]).spec_index() as int,
            0,
        )[0],
        q < root_items(ir).len() ==> cg_pcre2_syntax::subset::ir_cgtoks(ir)[q] == cg_pcre2_syntax::subset::cigt(
            ir.nodes@,
            root_items(ir)[q].spec_index() as int,
            0,
        )[0],
        q == root_items(ir).len() ==> cg_pcre2_syntax::subset::ir_cgtoks(ir).len() == q,
        q == root_items(ir).len() - 1 ==> cg_pcre2_syntax::subset::ir_cgtoks(ir).len() == q + cg_pcre2_syntax::subset::cigt(
            ir.nodes@,
            root_items(ir)[q].spec_index() as int,
            0,
        ).len(),
{
    let n = ir.nodes@;
    let r = ir.root.spec_index() as int;
    let items = root_items(ir);
    let ts = cg_pcre2_syntax::subset::ir_cgtoks(ir);
    lemma_cat_items(ir);
    let pre = cg_pcre2_syntax::subset::cigts(n, items.subrange(0, q), r, 0);
    lemma_cigts_ones(n, items.subrange(0, q), r);
    if q < items.len() {
        lemma_cat_at(ir, q);
        assert forall|j: int| 0 <= j < q implies ts[j] == pre[j] by {}
    } else {
        assert(items.subrange(0, q) =~= items);
        assert forall|j: int| 0 <= j < q implies ts[j] == pre[j] by {}
    }
    assert forall|j: int| 0 <= j < q implies ts[j] == cg_pcre2_syntax::subset::cigt(n, (#[trigger] items[j]).spec_index() as int, 0)[0] by {
        assert(ts[j] == pre[j]);
        assert(items.subrange(0, q)[j] == items[j]);
    }
}

/// The lead a root `Concat` gives its elements ([`gflat`]) is that of
/// [`lead_toks`].
///
/// [`gflat`]: crate::direct::grp_common::gflat
#[verifier::spinoff_prover]
proof fn lemma_cat_lead(ir: &Ir)
    requires
        cg_pcre2_syntax::subset::ir_is_cgseq(ir),
        ir.nodes@[ir.root.spec_index() as int].kind is Concat,
        anc_ends(cg_pcre2_syntax::subset::ir_cgtoks(ir)),
    ensures
        crate::direct::lead_chars(crate::direct::grp_common::gflat(cg_pcre2_syntax::subset::ir_cgtoks(ir))) == crate::direct::lead_chars(
            lead_toks(ir),
        ),
{
    let n = ir.nodes@;
    let items = root_items(ir);
    let nn = items.len() as int;
    let ts = cg_pcre2_syntax::subset::ir_cgtoks(ir);
    let off = lead_from(ir);
    let end = lead_to(ir);
    let ks = lead_toks(ir);
    let tail = if end < nn {
        1int
    } else {
        0int
    };
    lemma_cat_items(ir);
    lemma_cat_span(ir);
    lemma_cat_ends(ir);
    let gf = crate::direct::grp_common::gflat(ts);
    crate::direct::lemma_lead_len(ks, 0);
    let m = crate::direct::lead_len(ks, 0);
    let q = off + m;
    assert forall|j: int| 0 <= j < q implies cg_pcre2_syntax::subset::cigt(n, (#[trigger] items[j]).spec_index() as int, 0).len() == 1 && (j
        >= off ==> cg_pcre2_syntax::subset::cigt(n, items[j].spec_index() as int, 0)[0] == cg_pcre2_syntax::subset::GTok::P(ks[j - off])) by {
        if j >= off {
            assert(crate::direct::lead_at(ks, j - off));
            assert(ks[j - off] == cg_pcre2_syntax::subset::node_tok(ir, items[j].spec_index() as int));
        }
    }
    lemma_cat_pre(ir, q);
    if m < ks.len() {
        assert(ts.len() >= q + 1 + tail);
        assert(ks[m] == cg_pcre2_syntax::subset::node_tok(ir, items[q].spec_index() as int));
        assert(!crate::direct::lead_at(ks, m));
        assert(!crate::direct::lead_at(gf, m));
    } else if q < nn {
        assert(ts.len() == q + tail);
    } else {
        assert(ts.len() == q);
    }
    assert(gf.len() >= m);
    assert forall|i: int| 0 <= i < m implies gf[i] == ks[i] by {
        assert(ts[i + off] == cg_pcre2_syntax::subset::cigt(n, items[i + off].spec_index() as int, 0)[0]);
    }
    assert forall|i: int| 0 <= i < m implies crate::direct::lead_at(gf, i) by {
        assert(crate::direct::lead_at(ks, i));
        assert(gf[i] == ks[i]);
    }
    crate::direct::lemma_lead_len_exact(gf, 0, m);
    assert(crate::direct::lead_chars(gf) =~= crate::direct::lead_chars(ks));
}

/// [`cigts`] of class 0 splits at `j`: the elements of the first `j`
/// subtrees, then those of the rest.
///
/// [`cigts`]: cg_pcre2_syntax::subset::cigts
proof fn lemma_cigts_split(nodes: Seq<ir::Node>, ids: Seq<ir::NodeId>, hi: int, j: int)
    requires
        0 <= j <= ids.len(),
    ensures
        cg_pcre2_syntax::subset::cigts(nodes, ids, hi, 0) == cg_pcre2_syntax::subset::cigts(nodes, ids.subrange(0, j), hi, 0)
            + cg_pcre2_syntax::subset::cigts(nodes, ids.subrange(j, ids.len() as int), hi, 0),
    decreases ids.len(),
{
    let s = ids.subrange(j, ids.len() as int);
    if j == ids.len() {
        assert(ids.subrange(0, j) =~= ids);
        assert(s.len() == 0);
        assert(cg_pcre2_syntax::subset::cigts(nodes, s, hi, 0) == Seq::<cg_pcre2_syntax::subset::GTok>::empty());
        assert(cg_pcre2_syntax::subset::cigts(nodes, ids, hi, 0) + Seq::<cg_pcre2_syntax::subset::GTok>::empty() =~= cg_pcre2_syntax::subset::cigts(
            nodes,
            ids,
            hi,
            0,
        ));
    } else {
        let d = ids.drop_last();
        lemma_cigts_split(nodes, d, hi, j);
        assert(d.subrange(0, j) =~= ids.subrange(0, j));
        assert(s.drop_last() =~= d.subrange(j, d.len() as int));
        assert(s.last() == ids.last());
        assert(cg_pcre2_syntax::subset::cigts(nodes, ids, hi, 0) =~= cg_pcre2_syntax::subset::cigts(nodes, ids.subrange(0, j), hi, 0)
            + cg_pcre2_syntax::subset::cigts(nodes, s, hi, 0));
    }
}

/// [`cigts`] of class 0 of one subtree is its elements.
///
/// [`cigts`]: cg_pcre2_syntax::subset::cigts
proof fn lemma_cigts_one(nodes: Seq<ir::Node>, ids: Seq<ir::NodeId>, hi: int)
    requires
        ids.len() == 1,
        ids[0].spec_index() < hi,
    ensures
        cg_pcre2_syntax::subset::cigts(nodes, ids, hi, 0) == cg_pcre2_syntax::subset::cigt(nodes, ids[0].spec_index() as int, 0),
{
    assert(ids.drop_last().len() == 0);
    assert(cg_pcre2_syntax::subset::cigts(nodes, ids.drop_last(), hi, 0) == Seq::<cg_pcre2_syntax::subset::GTok>::empty());
    assert(ids.last() == ids[0]);
    assert(cg_pcre2_syntax::subset::cigts(nodes, ids, hi, 0) =~= cg_pcre2_syntax::subset::cigt(nodes, ids[0].spec_index() as int, 0));
}

/// Subtrees of at least one element each have at least as many elements
/// together ([`cigts`] of class 0).
///
/// [`cigts`]: cg_pcre2_syntax::subset::cigts
proof fn lemma_cigts_len(nodes: Seq<ir::Node>, ids: Seq<ir::NodeId>, hi: int)
    requires
        forall|i: int| 0 <= i < ids.len() ==> (#[trigger] ids[i]).spec_index() < hi && cg_pcre2_syntax::subset::cigt(
            nodes,
            ids[i].spec_index() as int,
            0,
        ).len() >= 1,
    ensures
        cg_pcre2_syntax::subset::cigts(nodes, ids, hi, 0).len() >= ids.len(),
    decreases ids.len(),
{
    if ids.len() > 0 {
        let d = ids.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies (#[trigger] d[i]).spec_index() < hi && cg_pcre2_syntax::subset::cigt(
            nodes,
            d[i].spec_index() as int,
            0,
        ).len() >= 1 by {
            assert(d[i] == ids[i]);
        }
        lemma_cigts_len(nodes, d, hi);
        assert(ids.last() == ids[ids.len() - 1]);
    }
}

/// Subtrees of one element each are those elements, in order ([`cigts`]
/// of class 0).
///
/// [`cigts`]: cg_pcre2_syntax::subset::cigts
proof fn lemma_cigts_ones(nodes: Seq<ir::Node>, ids: Seq<ir::NodeId>, hi: int)
    requires
        forall|i: int| 0 <= i < ids.len() ==> (#[trigger] ids[i]).spec_index() < hi && cg_pcre2_syntax::subset::cigt(
            nodes,
            ids[i].spec_index() as int,
            0,
        ).len() == 1,
    ensures
        cg_pcre2_syntax::subset::cigts(nodes, ids, hi, 0).len() == ids.len(),
        forall|i: int| 0 <= i < ids.len() ==> #[trigger] cg_pcre2_syntax::subset::cigts(nodes, ids, hi, 0)[i] == cg_pcre2_syntax::subset::cigt(
            nodes,
            ids[i].spec_index() as int,
            0,
        )[0],
    decreases ids.len(),
{
    if ids.len() > 0 {
        let d = ids.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies (#[trigger] d[i]).spec_index() < hi && cg_pcre2_syntax::subset::cigt(
            nodes,
            d[i].spec_index() as int,
            0,
        ).len() == 1 by {
            assert(d[i] == ids[i]);
        }
        lemma_cigts_ones(nodes, d, hi);
        let a = cg_pcre2_syntax::subset::cigts(nodes, d, hi, 0);
        let e = cg_pcre2_syntax::subset::cigt(nodes, ids.last().spec_index() as int, 0);
        assert(ids.last() == ids[ids.len() - 1]);
        assert(cg_pcre2_syntax::subset::cigts(nodes, ids, hi, 0) =~= a + e);
        assert forall|i: int| 0 <= i < ids.len() implies #[trigger] cg_pcre2_syntax::subset::cigts(nodes, ids, hi, 0)[i]
            == cg_pcre2_syntax::subset::cigt(nodes, ids[i].spec_index() as int, 0)[0] by {
            if i < d.len() {
                assert(d[i] == ids[i]);
                assert(a[i] == cg_pcre2_syntax::subset::cigt(nodes, d[i].spec_index() as int, 0)[0]);
            }
        }
    }
}

/// How many groups `a` then `b` leave open after their first `i`
/// elements: `a`'s, or once past `a`, all `a` leaves open and `b`'s.
proof fn lemma_gdepth_cat(a: Seq<cg_pcre2_syntax::subset::GTok>, b: Seq<cg_pcre2_syntax::subset::GTok>, i: int)
    requires
        0 <= i <= a.len() + b.len(),
    ensures
        crate::direct::grp_common::gdepth(a + b, i) == if i <= a.len() {
            crate::direct::grp_common::gdepth(a, i)
        } else {
            crate::direct::grp_common::gdepth(a, a.len() as int) + crate::direct::grp_common::gdepth(b, i - a.len())
        },
    decreases i,
{
    if i > 0 {
        lemma_gdepth_cat(a, b, i - 1);
        assert(crate::direct::grp_common::gdepth(b, 0) == 0);
        if i <= a.len() {
            assert((a + b)[i - 1] == a[i - 1]);
        } else {
            assert((a + b)[i - 1] == b[i - 1 - a.len()]);
        }
    }
}

/// The elements `ts` close every group they open, and none before it
/// opens.
spec fn gbal(ts: Seq<cg_pcre2_syntax::subset::GTok>) -> bool {
    &&& crate::direct::grp_common::gdepth(ts, ts.len() as int) == 0
    &&& forall|i: int| 0 <= i <= ts.len() ==> #[trigger] crate::direct::grp_common::gdepth(ts, i) >= 0
}

/// [`gbal`], every `|` inside a group.
spec fn gnest(ts: Seq<cg_pcre2_syntax::subset::GTok>) -> bool {
    &&& gbal(ts)
    &&& forall|i: int| 0 <= i < ts.len() && (#[trigger] ts[i]) is Bar ==> crate::direct::grp_common::gdepth(ts, i) >= 1
}

/// [`gnest`] elements have no `|` outside every group.
proof fn lemma_gnest_top(ts: Seq<cg_pcre2_syntax::subset::GTok>)
    requires
        gnest(ts),
    ensures
        !crate::direct::grp_common::top_bar(ts, ts.len() as int),
{
}

/// [`gbal`] and [`gnest`] hold of two runs of elements together if they
/// hold of each.
proof fn lemma_gbal_cat(a: Seq<cg_pcre2_syntax::subset::GTok>, b: Seq<cg_pcre2_syntax::subset::GTok>)
    ensures
        gbal(a) && gbal(b) ==> gbal(a + b),
        gnest(a) && gnest(b) ==> gnest(a + b),
{
    let ab = a + b;
    if gbal(a) && gbal(b) {
        assert forall|i: int| 0 <= i <= ab.len() implies #[trigger] crate::direct::grp_common::gdepth(ab, i) >= 0 by {
            lemma_gdepth_cat(a, b, i);
        }
        lemma_gdepth_cat(a, b, ab.len() as int);
        if gnest(a) && gnest(b) {
            assert forall|i: int| 0 <= i < ab.len() && (#[trigger] ab[i]) is Bar implies crate::direct::grp_common::gdepth(ab, i) >= 1 by {
                lemma_gdepth_cat(a, b, i);
                if i < a.len() {
                    assert(ab[i] == a[i]);
                } else {
                    assert(ab[i] == b[i - a.len()]);
                    assert(crate::direct::grp_common::gdepth(b, 0) == 0);
                }
            }
        }
    }
}

/// A group of [`gbal`] elements is [`gnest`].
proof fn lemma_gbal_wrap(o: cg_pcre2_syntax::subset::GTok, b: Seq<cg_pcre2_syntax::subset::GTok>, c: cg_pcre2_syntax::subset::GTok)
    requires
        o is Open,
        c is Close,
        gbal(b),
    ensures
        gnest(seq![o] + b + seq![c]),
{
    let ob = seq![o] + b;
    let w = ob + seq![c];
    assert(crate::direct::grp_common::gdepth(seq![o], 0) == 0);
    assert(crate::direct::grp_common::gdepth(seq![o], 1) == 1);
    assert(crate::direct::grp_common::gdepth(seq![c], 0) == 0);
    assert(crate::direct::grp_common::gdepth(seq![c], 1) == -1);
    assert forall|i: int| 0 <= i <= ob.len() implies #[trigger] crate::direct::grp_common::gdepth(ob, i) == if i == 0 {
        0
    } else {
        1 + crate::direct::grp_common::gdepth(b, i - 1)
    } by {
        lemma_gdepth_cat(seq![o], b, i);
    }
    assert forall|i: int| 0 <= i <= w.len() implies #[trigger] crate::direct::grp_common::gdepth(w, i) >= 0 by {
        lemma_gdepth_cat(ob, seq![c], i);
        if i <= ob.len() {
            assert(crate::direct::grp_common::gdepth(ob, i) >= 0);
        } else {
            assert(crate::direct::grp_common::gdepth(ob, ob.len() as int) == 1);
        }
    }
    lemma_gdepth_cat(ob, seq![c], w.len() as int);
    assert(crate::direct::grp_common::gdepth(ob, ob.len() as int) == 1);
    assert forall|i: int| 0 <= i < w.len() && (#[trigger] w[i]) is Bar implies crate::direct::grp_common::gdepth(w, i) >= 1 by {
        lemma_gdepth_cat(ob, seq![c], i);
        if i == 0 {
            assert(w[0] == o);
        } else if i < ob.len() {
            assert(crate::direct::grp_common::gdepth(ob, i) == 1 + crate::direct::grp_common::gdepth(b, i - 1));
        } else {
            assert(w[i] == c);
        }
    }
}

/// The elements of an IR subtree ([`cigt`]) are [`gbal`], and of a
/// piece [`gnest`].
///
/// [`cigt`]: cg_pcre2_syntax::subset::cigt
proof fn lemma_cigt_bal(nodes: Seq<ir::Node>, k: int, c: int)
    ensures
        gbal(cg_pcre2_syntax::subset::cigt(nodes, k, c)),
        c == 0 ==> gnest(cg_pcre2_syntax::subset::cigt(nodes, k, c)),
    decreases k, c, 0int,
{
    let e = cg_pcre2_syntax::subset::cigt(nodes, k, c);
    assert(crate::direct::grp_common::gdepth(e, 0) == 0);
    if 0 <= k < nodes.len() && 0 <= c <= 2 {
        if c == 2 && nodes[k].kind is Alternation {
            lemma_cigts_bal(nodes, nodes[k].kind->Alternation_0@, k, 1);
        } else if c >= 1 && nodes[k].kind is Concat {
            lemma_cigts_bal(nodes, nodes[k].kind->Concat_0@, k, 0);
        } else if c >= 1 {
            lemma_cigt_bal(nodes, k, c - 1);
        } else if nodes[k].kind is Group || nodes[k].kind is Capture {
            let ch = cg_pcre2_syntax::subset::igch(nodes[k].kind);
            if ch < k {
                lemma_cigt_bal(nodes, ch, 2);
                lemma_gbal_wrap(
                    cg_pcre2_syntax::subset::GTok::Open(nodes[k].kind is Capture),
                    cg_pcre2_syntax::subset::cigt(nodes, ch, 2),
                    cg_pcre2_syntax::subset::GTok::Close(false),
                );
            }
        } else if nodes[k].kind is Repeat && nodes[k].kind->Repeat_0.child.spec_index() >= k {
        } else if nodes[k].kind is Repeat && (nodes[nodes[k].kind->Repeat_0.child.spec_index() as int].kind is Group
            || nodes[nodes[k].kind->Repeat_0.child.spec_index() as int].kind is Capture) {
            if cg_pcre2_syntax::subset::igrp(nodes, k) {
                let ch = cg_pcre2_syntax::subset::igrch(nodes, k);
                lemma_cigt_bal(nodes, ch, 2);
                lemma_gbal_wrap(
                    cg_pcre2_syntax::subset::GTok::Open(nodes[nodes[k].kind->Repeat_0.child.spec_index() as int].kind is Capture),
                    cg_pcre2_syntax::subset::cigt(nodes, ch, 2),
                    cg_pcre2_syntax::subset::GTok::Close(true),
                );
            }
        } else {
            assert(e.len() == 1);
            assert(!(e[0] is Open) && !(e[0] is Close) && !(e[0] is Bar));
            assert(crate::direct::grp_common::gdepth(e, 1) == 0);
        }
    }
}

/// The elements of IR subtrees ([`cigts`]) are [`gbal`], and of pieces
/// [`gnest`].
///
/// [`cigts`]: cg_pcre2_syntax::subset::cigts
proof fn lemma_cigts_bal(nodes: Seq<ir::Node>, ids: Seq<ir::NodeId>, hi: int, c: int)
    ensures
        gbal(cg_pcre2_syntax::subset::cigts(nodes, ids, hi, c)),
        c == 0 ==> gnest(cg_pcre2_syntax::subset::cigts(nodes, ids, hi, c)),
    decreases hi, c, ids.len(),
{
    let e = cg_pcre2_syntax::subset::cigts(nodes, ids, hi, c);
    if ids.len() == 0 {
        assert(crate::direct::grp_common::gdepth(e, 0) == 0);
    } else {
        let x = ids.last().spec_index() as int;
        let d = cg_pcre2_syntax::subset::cigts(nodes, ids.drop_last(), hi, c);
        let bar: Seq<cg_pcre2_syntax::subset::GTok> = if c == 1 && ids.len() > 1 {
            seq![cg_pcre2_syntax::subset::GTok::Bar]
        } else {
            Seq::empty()
        };
        let t: Seq<cg_pcre2_syntax::subset::GTok> = if x < hi {
            cg_pcre2_syntax::subset::cigt(nodes, x, c)
        } else {
            Seq::empty()
        };
        lemma_cigts_bal(nodes, ids.drop_last(), hi, c);
        if x < hi {
            lemma_cigt_bal(nodes, x, c);
        } else {
            assert(crate::direct::grp_common::gdepth(t, 0) == 0);
        }
        assert(crate::direct::grp_common::gdepth(bar, 0) == 0);
        if bar.len() == 1 {
            assert(crate::direct::grp_common::gdepth(bar, 1) == 0);
        }
        lemma_gbal_cat(d, bar);
        lemma_gbal_cat(d + bar, t);
        assert(e == d + bar + t);
    }
}

/// Elements `a` and `b` read alike by a lead: the same but for a piece's
/// token, a character in one only if the same character in the other.
spec fn gsame(a: cg_pcre2_syntax::subset::GTok, b: cg_pcre2_syntax::subset::GTok) -> bool {
    &&& (a is P) == (b is P)
    &&& !(a is P) ==> a == b
    &&& lead_tok(gel_tok(a)) == lead_tok(gel_tok(b))
    &&& lead_tok(gel_tok(a)) ==> gel_tok(a) == gel_tok(b)
}

/// Runs of elements alike open and close groups alike.
proof fn lemma_gdepth_same(a: Seq<cg_pcre2_syntax::subset::GTok>, b: Seq<cg_pcre2_syntax::subset::GTok>, i: int)
    requires
        a.len() == b.len(),
        0 <= i <= a.len(),
        forall|t: int| 0 <= t < a.len() ==> gsame(#[trigger] a[t], b[t]),
    ensures
        crate::direct::grp_common::gdepth(a, i) == crate::direct::grp_common::gdepth(b, i),
    decreases i,
{
    if i > 0 {
        lemma_gdepth_same(a, b, i - 1);
        assert(gsame(a[i - 1], b[i - 1]));
    }
}

/// Runs of elements alike ([`gsame`]) have the same lead and their
/// anchors in the same places.
proof fn lemma_glead_same(a: Seq<cg_pcre2_syntax::subset::GTok>, b: Seq<cg_pcre2_syntax::subset::GTok>)
    requires
        a.len() == b.len(),
        forall|t: int| 0 <= t < a.len() ==> gsame(#[trigger] a[t], b[t]),
    ensures
        crate::direct::grp_common::glead_chars(a) == crate::direct::grp_common::glead_chars(b),
        forall|t: int| 0 <= t < a.len() ==> ((#[trigger] a[t]) is A <==> b[t] is A),
{
    assert forall|t: int| 0 <= t < a.len() implies ((#[trigger] a[t]) is A <==> b[t] is A) by {
        assert(gsame(a[t], b[t]));
    }
    assert forall|i: int| 0 <= i <= a.len() implies #[trigger] crate::direct::grp_common::gdepth(a, i) == crate::direct::grp_common::gdepth(
        b,
        i,
    ) by {
        lemma_gdepth_same(a, b, i);
    }
    let n = a.len() as int;
    if crate::direct::grp_common::top_bar(a, n) {
        let i = choose|i: int| 0 <= i < n && #[trigger] a[i] is Bar && crate::direct::grp_common::gdepth(a, i) == 0;
        assert(gsame(a[i], b[i]));
        assert(b[i] is Bar && crate::direct::grp_common::gdepth(b, i) == 0);
    }
    if crate::direct::grp_common::top_bar(b, n) {
        let i = choose|i: int| 0 <= i < n && #[trigger] b[i] is Bar && crate::direct::grp_common::gdepth(b, i) == 0;
        assert(gsame(a[i], b[i]));
        assert(a[i] is Bar && crate::direct::grp_common::gdepth(a, i) == 0);
    }
    if n > 0 {
        assert(a.last() == a[n - 1] && b.last() == b[n - 1]);
    }
    assert(crate::direct::grp_common::lead_off(a) == crate::direct::grp_common::lead_off(b));
    assert(crate::direct::grp_common::lead_len_of(a) == crate::direct::grp_common::lead_len_of(b));
    let fa = crate::direct::grp_common::gflat(a);
    let fb = crate::direct::grp_common::gflat(b);
    let o = crate::direct::grp_common::lead_off(a);
    assert forall|i: int| 0 <= i < fa.len() implies lead_tok(#[trigger] fa[i]) == lead_tok(fb[i]) && (lead_tok(fa[i]) ==> fa[i]
        == fb[i]) by {
        assert(gsame(a[i + o], b[i + o]));
        assert(fa[i] == gel_tok(a[i + o]));
        assert(fb[i] == gel_tok(b[i + o]));
    }
    crate::direct::lemma_lead_len(fa, 0);
    let e = crate::direct::lead_len(fa, 0);
    assert forall|k: int| 0 <= k < e implies crate::direct::lead_at(fb, k) by {
        assert(crate::direct::lead_at(fa, k));
        assert(lead_tok(fa[k]));
    }
    if e < fa.len() {
        assert(!crate::direct::lead_at(fa, e));
        assert(!lead_tok(fa[e]));
    }
    crate::direct::lemma_lead_len_exact(fb, 0, e);
    assert forall|k: int| 0 <= k < e implies crate::direct::tok_pair(#[trigger] fa[k]) == crate::direct::tok_pair(fb[k]) by {
        assert(crate::direct::lead_at(fa, k));
        assert(lead_tok(fa[k]));
    }
    assert(crate::direct::lead_chars(fa) =~= crate::direct::lead_chars(fb));
}

/// Auto-possessification keeps the lead of a pattern of alternatives and
/// groups and where its anchors stand: it changes only a repeat's greed.
pub(crate) proof fn lemma_glead_possessed(ts: Seq<cg_pcre2_syntax::subset::GTok>, on: bool)
    ensures
        crate::direct::grp_common::glead_chars(crate::compile::gseq::gpossessed(ts, on)) == crate::direct::grp_common::glead_chars(ts),
        anc_ends(ts) ==> anc_ends(crate::compile::gseq::gpossessed(ts, on)),
{
    let ps = crate::compile::gseq::gpossessed(ts, on);
    assert forall|t: int| 0 <= t < ps.len() implies gsame(#[trigger] ps[t], ts[t]) by {
        if on && crate::compile::gseq::gchosen_at(ts, t) {
            assert(ts[t] is P && ts[t]->P_0 is Rep);
        }
    }
    lemma_glead_same(ps, ts);
}

/// A piece of a sequence as [`lead_item`] reads it: a literal character
/// below 0x80, its token's character; a caseless one with one other case,
/// both below 0x80, its token's pair; or no literal at all.
spec fn lead_ok(ir: &Ir, k: int) -> bool {
    let kind = ir.nodes@[k].kind;
    let t = cg_pcre2_syntax::subset::node_tok(ir, k);
    &&& 0 <= k < ir.nodes@.len()
    &&& kind is Literal || kind is CaselessLiteral || kind is AnyChar || kind is AnyNotNewline || kind is Class || kind is Repeat
        || kind is Group || kind is Capture || kind is Alternation
    &&& (t is Char || t is CharI) == (kind is Literal || kind is CaselessLiteral)
    &&& kind matches ir::NodeKind::Literal(c) ==> c < 0x80 && t == cg_pcre2_syntax::subset::rep_tok(
        cg_pcre2_syntax::subset::Tok::Char(c),
        ir.nodes@[k].options.compile,
    )
    &&& kind matches ir::NodeKind::CaselessLiteral(cc) ==> cc.c < 0x80 && cc.others@.len() == 1 && cc.others@[0] < 0x80
        && t == cg_pcre2_syntax::subset::Tok::CharI(cc.c, cc.others@[0])
}

/// A piece of a sequence is one [`lead_item`] reads ([`lead_ok`]).
proof fn lemma_lead_piece(ir: &Ir, k: int)
    requires
        cg_pcre2_syntax::subset::ir_piece_at(ir, k),
    ensures
        lead_ok(ir, k),
{
}

/// [`lead_item`] on a piece of a sequence ([`lead_ok`]) of token `t`: a
/// character, caseless or not, is pushed as its token's pair while there
/// is room; anything else ends the run, the lead as it was.
proof fn lemma_lead_item(ir: &Ir, k: int, t: cg_pcre2_syntax::subset::Tok, l0: driver::Lead, l1: driver::Lead, r: bool)
    requires
        lead_ok(ir, k),
        t == cg_pcre2_syntax::subset::node_tok(ir, k),
        lead_item_post(&ir.nodes@[k].kind, l0, l1, r),
    ensures
        (t is Char || t is CharI) ==> {
            &&& r == (l0.len < driver::LEAD_MAX)
            &&& (r ==> driver::Lead::pushed(
                l0,
                l1,
                crate::direct::tok_pair(t).0 as u8,
                crate::direct::tok_pair(t).1 as u8,
            ))
            &&& (!r ==> l1 == l0)
        },
        !(t is Char || t is CharI) ==> !r && l1 == l0,
{
}

/// A root `Concat` of `ir` leads with an anchor.
spec fn root_anc(ir: &Ir) -> bool {
    let r = ir.root.spec_index() as int;
    ir.nodes@[r].kind matches ir::NodeKind::Concat(items) && items@.len() > 0 && ir.nodes@[items@[0].spec_index() as int].kind is Assertion
}

/// How many of the tokens a lead reads from items `off` to `end` come
/// before item `i`.
spec fn lead_pos(i: int, off: int, end: int) -> int {
    if i <= off {
        0
    } else if i >= end {
        end - off
    } else {
        i - off
    }
}

/// [`lead_of`] of a root whose tokens are `ks` (`run`): read as
/// [`lead_req`] says.
#[verifier::spinoff_prover]
fn lead_of_run(
    ir: &Ir,
    Ghost(run): Ghost<bool>,
    Ghost(off): Ghost<int>,
    Ghost(end): Ghost<int>,
    Ghost(ks): Ghost<Seq<cg_pcre2_syntax::subset::Tok>>,
) -> (r: driver::Lead)
    requires
        run ==> lead_req(ir, off, end, ks),
    ensures
        run ==> crate::direct::run_lead(crate::direct::lead_chars(ks), r),
        r.len != 0 && crate::analysis::study::plain_ir(ir) ==> crate::analysis::study::root_lit(ir) || root_anc(ir),
{
    let ghost cs = crate::direct::lead_chars(ks);
    let ghost rt = ir.root.spec_index() as int;
    let ghost plain = crate::analysis::study::plain_ir(ir);
    let mut lead = driver::Lead::empty();
    proof {
        crate::direct::lemma_lead_empty(cs, lead);
        if run {
            crate::direct::lemma_lead_prefix(ks, 0);
        }
    }
    let root = match ir.get(ir.root) {
        Some(n) => n,
        None => return lead,
    };
    match &root.kind {
        ir::NodeKind::Concat(items) => {
            let mut i = 0;
            while i < items.len()
                invariant
                    i <= items@.len(),
                    cs == crate::direct::lead_chars(ks),
                    rt == ir.root.spec_index(),
                    run ==> *root == ir.nodes@[rt],
                    run ==> 0 <= off <= end <= items@.len() && ks.len() == end - off,
                    run ==> forall|j: int| 0 <= j < ks.len() ==> #[trigger] ks[j] == cg_pcre2_syntax::subset::node_tok(
                        ir,
                        items@[j + off].spec_index() as int,
                    ) && lead_ok(ir, items@[j + off].spec_index() as int),
                    run ==> forall|j: int| 0 <= j < items@.len() && !(off <= j < end) ==> lead_anc(ir, (#[trigger] items@[j]).spec_index() as int),
                    run ==> forall|j: int| 0 <= j < lead_pos(i as int, off, end) ==> crate::direct::lead_at(ks, j),
                    run ==> crate::direct::run_lead(cs.subrange(0, lead_pos(i as int, off, end)), lead),
                    plain == crate::analysis::study::plain_ir(ir),
                    rt == ir.root.spec_index(),
                    plain ==> *root == ir.nodes@[rt] && root.kind == ir::NodeKind::Concat(*items),
                    plain && lead.len != 0 ==> i > 0,
                    plain && i > 0 ==> crate::analysis::study::lit_kind(&ir.nodes@[items@[0].spec_index() as int].kind)
                        || ir.nodes@[items@[0].spec_index() as int].kind is Assertion,
                decreases items@.len() - i,
            {
                let node = match ir.get(items[i]) {
                    Some(n) => n,
                    None => return lead,
                };
                proof {
                    if plain {
                        assert(crate::analysis::study::plain_node(ir.nodes@, rt));
                        assert(ir::children_below(&ir.nodes@[rt].kind, rt));
                        assert(items@[i as int].spec_index() < rt);
                        assert(crate::analysis::study::plain_node(ir.nodes@, items@[i as int].spec_index() as int));
                    }
                }
                let ghost on = run && off <= i as int && (i as int) < end;
                let ghost k = i as int - off;
                proof {
                    if on {
                        assert(lead_pos(i as int, off, end) == k);
                        assert(lead_pos(i + 1, off, end) == k + 1);
                        crate::direct::lemma_lead_prefix(ks, k);
                        assert(ks[k] == cg_pcre2_syntax::subset::node_tok(ir, items@[i as int].spec_index() as int));
                    } else if run {
                        assert(lead_anc(ir, items@[i as int].spec_index() as int));
                        assert(lead_pos(i + 1, off, end) == lead_pos(i as int, off, end));
                    }
                }
                let ghost l0 = lead;
                let pushed = lead_item(ir, &node.kind, &mut lead);
                proof {
                    if on {
                        lemma_lead_item(ir, items@[i as int].spec_index() as int, ks[k], l0, lead, pushed);
                        if crate::direct::lead_at(ks, k) {
                            assert forall|j: int| 0 <= j < k + 1 implies crate::direct::lead_at(ks, j) by {}
                            crate::direct::lemma_lead_prefix(ks, k + 1);
                            assert(cs[k] == crate::direct::tok_pair(ks[k]));
                        }
                    }
                }
                if !pushed {
                    proof {
                        if run {
                            if crate::direct::lead_at(ks, k) {
                                crate::direct::lemma_lead_full(cs, k, lead);
                            } else {
                                assert(cs.subrange(0, k) =~= cs);
                            }
                        }
                    }
                    return lead;
                }
                proof {
                    if on {
                        crate::direct::lemma_lead_push(cs, k, l0, lead);
                    }
                }
                i += 1;
            }
            proof {
                if run {
                    assert(lead_pos(i as int, off, end) == ks.len());
                    crate::direct::lemma_lead_prefix(ks, ks.len() as int);
                    assert(cs.subrange(0, ks.len() as int) =~= cs);
                }
            }
        },
        kind => {
            let ghost l0 = lead;
            // (Its answer is read only by the proof: the run ends here.)
            let _pushed = lead_item(ir, kind, &mut lead);
            proof {
                if run {
                    crate::direct::lemma_lead_len(ks, 0);
                    if ir.nodes@[rt].kind is Empty || ir.nodes@[rt].kind is Assertion {
                        assert(cs.subrange(0, 0) =~= cs);
                    } else {
                        lemma_lead_item(ir, rt, ks[0], l0, lead, _pushed);
                        if crate::direct::lead_at(ks, 0) {
                            crate::direct::lemma_lead_len(ks, 1);
                            assert(cs[0] == crate::direct::tok_pair(ks[0]));
                            crate::direct::lemma_lead_push(cs, 0, l0, lead);
                            assert(cs.subrange(0, 1) =~= cs);
                        } else {
                            assert(cs.subrange(0, 0) =~= cs);
                        }
                    }
                }
            }
        },
    }
    lead
}

/// What [`lead_item`] does with `kind`, from `l0` to `l1`, answering `r`.
spec fn lead_item_post(kind: &ir::NodeKind, l0: driver::Lead, l1: driver::Lead, r: bool) -> bool {
    &&& kind matches ir::NodeKind::Literal(c) ==> (*c <= 0xff ==> {
        &&& r == (l0.len < driver::LEAD_MAX)
        &&& (r ==> driver::Lead::pushed(l0, l1, *c as u8, *c as u8))
        &&& (!r ==> l1 == l0)
    })
    &&& kind matches ir::NodeKind::CaselessLiteral(cc) ==> (cc.others@.len() == 1 && cc.c <= 0xff && cc.others@[0] <= 0xff ==> {
        &&& r == (l0.len < driver::LEAD_MAX)
        &&& (r ==> driver::Lead::pushed(l0, l1, cc.c as u8, cc.others@[0] as u8))
        &&& (!r ==> l1 == l0)
    })
    &&& kind is Empty || kind is Assertion ==> r && l1 == l0
    &&& kind is AnyChar || kind is AnyNotNewline || kind is Class || kind is Repeat || kind is Group || kind is Capture
        || kind is Alternation ==> !r && l1 == l0
    &&& l1.len != l0.len ==> r && crate::analysis::study::lit_kind(kind)
    &&& r ==> crate::analysis::study::lit_kind(kind) || kind is Empty || kind is Assertion || kind is Lookaround
}

/// Adds `kind` to `lead` when it continues a leading literal run: an
/// anchor, the empty string or a lookbehind whose body is a literal run
/// ([`literal_run`]) adds nothing (a lookbehind marks the lead
/// `behind`), a literal below 256 adds itself, and a
/// caseless literal with one other case, both below 256, adds the pair.
/// Whether the run goes on.
fn lead_item(ir: &Ir, kind: &ir::NodeKind, lead: &mut driver::Lead) -> (r: bool)
    ensures
        lead_item_post(kind, *old(lead), *final(lead), r),
{
    match kind {
        ir::NodeKind::Empty | ir::NodeKind::Assertion(_) => true,
        ir::NodeKind::Lookaround(l) => {
            let skips = matches!(l.direction, ir::LookDirection::Behind) && literal_run(ir, l.child);
            if skips {
                lead.behind = true;
            }
            skips
        },
        ir::NodeKind::Literal(c) => match u8::try_from(*c) {
            Ok(c) => lead.push(c, c),
            Err(_) => false,
        },
        ir::NodeKind::CaselessLiteral(cc) => {
            if cc.others.len() != 1 {
                return false;
            }
            match (u8::try_from(cc.c), u8::try_from(cc.others[0])) {
                (Ok(a), Ok(b)) => lead.push(a, b),
                _ => false,
            }
        },
        _ => false,
    }
}

/// Node `id` is a literal run: a literal or caseless literal, the empty
/// string, or a sequence of them, which matches at a position with no
/// backtracking.
fn literal_run(ir: &Ir, id: ir::NodeId) -> bool {
    let node = match ir.get(id) {
        Some(n) => n,
        None => return false,
    };
    match &node.kind {
        ir::NodeKind::Concat(items) => {
            let mut i = 0;
            while i < items.len()
                decreases items@.len() - i,
            {
                match ir.get(items[i]) {
                    Some(n) => {
                        if !literal_item(&n.kind) {
                            return false;
                        }
                    },
                    None => return false,
                }
                i += 1;
            }
            true
        },
        kind => literal_item(kind),
    }
}

/// A literal, a caseless literal or the empty string.
fn literal_item(kind: &ir::NodeKind) -> bool {
    matches!(kind, ir::NodeKind::Empty | ir::NodeKind::Literal(_) | ir::NodeKind::CaselessLiteral(_))
}

/// The pattern has a verb (`ir.nodes.iter().any(..)`).
fn has_verb(ir: &Ir) -> (r: bool)
    ensures
        r ==> exists|k: int| 0 <= k < ir.nodes@.len() && #[trigger] ir.nodes@[k].kind is Verb,
{
    let mut i = 0;
    while i < ir.nodes.len()
        decreases ir.nodes@.len() - i,
    {
        if matches!(ir.nodes[i].kind, ir::NodeKind::Verb(_)) {
            return true;
        }
        i += 1;
    }
    false
}

/// The pattern has no capture group and a lookbehind with two or more
/// branches whose first steps back a variable length range, which the
/// compile may try length by length (`compile::adv::per_branch`,
/// `order_free`): a partial match runs on the pattern compiled per branch
/// ([`Program::reorders`], #2437). Where the branches' ranges differ, or
/// the order can change a complete match, the program is already per
/// branch, and the partial match's compile gives the same program.
// Nested `if`s, not a let chain, which Verus does not support.
#[allow(clippy::collapsible_if)]
fn shared_behind(ir: &Ir) -> bool {
    if ir.captures != 0 {
        return false;
    }
    let mut i = 0;
    while i < ir.nodes.len()
        decreases ir.nodes@.len() - i,
    {
        if let ir::NodeKind::Lookaround(l) = &ir.nodes[i].kind {
            if matches!(l.direction, ir::LookDirection::Behind) && l.branches.len() >= 2 && l.branches[0].min
                != l.branches[0].max {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Compiles `pattern` for `U`'s library. The option words have already
/// passed [`CompileOptions::check_bits`] and the length check. A compiled
/// size over `max_pattern_compiled_length` is
/// `PCRE2_ERROR_PATTERN_COMPILED_SIZE_TOO_BIG`.
///
/// A pattern the fast tier takes ([`fast_ok`]) gets the same VM program
/// and start bitmap, with the rest of the study, the literal facts and the
/// linear engine left to its tier-up ([`Tier`]).
pub(crate) fn compile<U: CodeUnit>(pattern: &[U], options: &CompileOptions) -> (r: Result<
    Compiled<U>,
    CompileError,
>)
    ensures
        r matches Ok(c) ==> c.info.size <= options.max_pattern_compiled_length,
        // The VM's compile-time `PCRE2_ANCHORED` is in `PCRE2_INFO_ALLOPTIONS`, so
        // in the pattern facts (LE1's `vm_anchored`).
        r matches Ok(c) ==> c.program.anchoring_in_facts(),
        // The VM program and the linear engine are over one IR (UB1 item 5).
        r matches Ok(c) ==> c.program.vm_linked(),
{
    if let Some(c) = compile_direct::<U>(pattern, options) {
        return c;
    }
    // A pattern the sequence emit declines (it does so at the first unit
    // of a `(` or `^`) goes to the grouped emit, then to the IR path.
    if let Some(c) = compile_grouped::<U>(pattern, options) {
        return c;
    }
    let front = front_in::<U>(pattern, options, true)?;
    let fast = front.fast;
    finish(pattern, front, options, fast, true, false)
}

/// The full compile of `pattern` for a partial match of a pattern whose
/// program [`Program::reorders`] (#2437): every lookbehind whose branches
/// share a variable length range is compiled per branch
/// (`compile::Settings::ordered`), as upstream tries them, so the hitend
/// its branches set is upstream's. No fast tier, and no linear engine,
/// which takes no partial match.
pub(crate) fn compile_ordered<U: CodeUnit>(pattern: &[U], options: &CompileOptions) -> (r: Result<
    Compiled<U>,
    CompileError,
>)
    ensures
        r matches Ok(c) ==> c.info.size <= options.max_pattern_compiled_length,
        r matches Ok(c) ==> c.program.anchoring_in_facts(),
        r matches Ok(c) ==> c.program.vm_linked(),
{
    let front = front_in::<U>(pattern, options, false)?;
    finish(pattern, front, options, false, true, true)
}

/// The direct emit's compile, when it takes the pattern
/// ([`crate::direct`]): its program on the fast tier, with the facts the
/// IR path reads off its IR given without one, and a tier-up that compiles
/// from the pattern. Only where the IR path's compile would be a fast-tier
/// one too ([`fast_ok`]); the program, the facts, the lead and the IR bits
/// are the IR path's ([`direct_emit_is_the_full_compile`]). The direct
/// emit reads the pattern once, the lead and start bitmap with its
/// pieces.
fn compile_direct<U: CodeUnit>(pattern: &[U], options: &CompileOptions) -> (r: Option<Result<Compiled<U>, CompileError>>)
    ensures
        r matches Some(Ok(c)) ==> c.info.size <= options.max_pattern_compiled_length,
        r matches Some(Ok(c)) ==> c.program.anchoring_in_facts(),
        r matches Some(Ok(c)) ==> c.program.vm_linked(),
{
    // Under UCP the study reads classes and caseless characters through
    // Unicode, which the direct emit's start bitmap does not follow.
    if U::WIDTH != Width::W8 || options.options & crate::options::AUTO_CALLOUT != 0
        || !tier_settings_ok(options, options.newline) || options.tables.is_some()
        || options.options & crate::options::UCP != 0
    {
        return None;
    }
    let tables = tables_of(options);
    let ghost t = tables;
    let (prog, lead, bitmap, possess) = crate::direct::compile_possess::<U>(pattern, options, tables)?;
    proof {
        let ts = cg_pcre2_syntax::subset::pat_otoks(pattern@, options.options);
        crate::direct::lemma_pat_pieces(pattern@, cg_pcre2_syntax::subset::pre_len(pattern@), cg_pcre2_syntax::subset::pre_opts(pattern@, options.options));
        cg_pcre2_syntax::subset::lemma_pat_otoks_len(pattern@, options.options);
        crate::direct::lemma_possessed_pieces(ts, crate::direct::possess_opts(options));
        crate::direct::lemma_seq_wf(&prog, crate::direct::direct_toks(pattern@, options), options, t);
        // Its classes have no ranges (`plain_classes`), so are sorted.
        vm::verify::lemma_classes_sorted_rangeless(prog.classes@);
    }
    let bits = IrBits { has_verb: false, has_recursion: false, not_empty: false, not_empty_at_start: false, reorders: false };
    Some(finish_tail(
        pattern,
        TailProgram::Compiled(prog),
        run_info_of(options),
        boxed(Vec::new()),
        bits,
        lead,
        options,
        // Fewer than `POSSESS_MAX` pieces, one call each: within upstream's
        // call budget (`possess::run_width`'s `possess_seq`).
        false,
        direct_rest(bitmap, possess, false),
    ))
}

/// The grouped direct emit's compile ([`crate::direct::grp`]), under
/// [`compile_direct`]'s settings: its program on the fast tier, with the
/// facts the IR path reads off a pattern of alternatives and groups' IR
/// ([`grun_info`]), and a tier-up that keeps its program and sets the
/// repeated pieces it made possessive from its mask, which it reads off
/// that program then ([`crate::direct::grp_mask::mask_of`],
/// [`front_kept`]), so a pattern that never tiers up computes no mask.
fn compile_grouped<U: CodeUnit>(pattern: &[U], options: &CompileOptions) -> (r: Option<Result<Compiled<U>, CompileError>>)
    ensures
        r matches Some(Ok(c)) ==> c.info.size <= options.max_pattern_compiled_length,
        r matches Some(Ok(c)) ==> c.program.anchoring_in_facts(),
        r matches Some(Ok(c)) ==> c.program.vm_linked(),
{
    if U::WIDTH != Width::W8 || options.options & crate::options::AUTO_CALLOUT != 0
        || !tier_settings_ok(options, options.newline) || options.tables.is_some()
        || options.options & crate::options::UCP != 0
    {
        return None;
    }
    let (prog, lead, bitmap) = crate::direct::grp::compile::<U>(pattern, options, tables_of(options))?;
    proof {
        // Its classes have no ranges (`plain_classes`), so are sorted.
        vm::verify::lemma_classes_sorted_rangeless(prog.classes@);
    }
    let n = prog.captures;
    let bits = IrBits { has_verb: false, has_recursion: false, not_empty: false, not_empty_at_start: false, reorders: false };
    Some(finish_tail(
        pattern,
        TailProgram::Compiled(prog),
        grun_info_of(options, n),
        boxed(Vec::new()),
        bits,
        lead,
        options,
        // Its repeats are decided within upstream's call budget
        // (`grp_common::Budget`, `possess::possess_gseq`): upstream's
        // walks spend more only where optional paths meet, which grows
        // with optional groups that the budget's 4 (2 E + 1) R < 1000
        // keeps to six or so (`x*` then ten `(?:y?)?` spend upstream's).
        false,
        direct_rest(bitmap, None, true),
    ))
}

/// What a direct emit's tier-up keeps of it besides its VM program, which
/// it copies ([`finish_kept`]): which repeats auto-possessification makes
/// possessive ([`crate::direct::compile_possess`]; for the grouped emit,
/// `grouped`, the tier-up reads them off the kept program instead,
/// [`crate::direct::grp_mask::mask_of`]), so the tier-up sets them on the
/// IR without deciding them again ([`front_kept`]).
#[derive(Clone, Copy)]
#[verifier::allow(autoderive_clone_without_spec)]
// The mask is held unpacked so that `grouped` fits in its padding: an
// `Option<Direct>` is 16 bytes, where a `Mask` field and `grouped` would
// make it 32, copied with every fast-tier compile.
pub(crate) struct Direct {
    mask: u64,
    n: u32,
    some: bool,
    grouped: bool,
}

impl Direct {
    /// The mask ([`crate::direct::Mask`]): `None` past 64 repeats.
    fn possess(&self) -> crate::direct::Mask {
        if self.some {
            Some((self.mask, self.n))
        } else {
            None
        }
    }
}

/// What a direct emit keeps: no front, so its tier-up makes the IR path's
/// front from the pattern with the possessive repeats `possess` gives,
/// the grouped emit's when `grouped` ([`front_kept`]), and keeps the fast
/// tier's VM program ([`finish_kept`]), and its start bitmap, the study's
/// ([`direct_emit_is_the_full_compile`], verus/theorems/DE1.md item 13).
fn direct_rest(bitmap: Option<[u8; 32]>, possess: crate::direct::Mask, grouped: bool) -> (r: Rest)
    ensures
        r matches Rest::Fast { bitmap: b, .. } && b == bitmap,
{
    let (mask, n, some) = match possess {
        Some((mask, n)) => (mask, n, true),
        None => (0, 0, false),
    };
    Rest::Fast { bitmap, direct: Some(Direct { mask, n, some, grouped }) }
}

/// DE1, the direct emit's equivalence (verus/theorems/DE1.md): for a
/// pattern the direct emit takes, the IR path's front and VM compile, with
/// the same tables, give the same program, by value; the same facts
/// ([`basic_info`]), lead ([`lead_of`]), name table and IR bits; and a
/// fast-tier compile ([`fast_ok`]) exactly where [`compile_direct`] takes
/// it; and, outside UCP (which [`compile_direct`] leaves to the IR path),
/// the same start bitmap ([`crate::analysis::study::start_bitmap`]), the
/// lead and the start bitmap being the ones [`crate::direct::compile`]
/// takes as it reads the pieces. Both then run [`finish_tail`] on equal
/// arguments. Verified, never run: it is the statement.
#[cfg(verus_keep_ghost)]
#[allow(dead_code)]
fn direct_emit_is_the_full_compile<U: CodeUnit>(pattern: &[U], options: &CompileOptions)
    requires
        options.tables is None,
{
    let td = tables_of(options);
    let ghost tdg = td;
    let Some((pd, ld, bd)) = crate::direct::compile::<U>(pattern, options, td) else {
        return;
    };
    // The IR path fails, if it does, only for want of memory.
    let fr = front_in::<U>(pattern, options, true);
    assert(compile::subset::heap_err(fr));
    let Ok(f) = fr else {
        return;
    };
    proof {
        use_type_invariant(&f);
        cg_pcre2_syntax::subset::lemma_pat_otoks_len(pattern@, options.options);
    }
    let pr = ir_program_is_direct(pattern, options, &f.ir, Ghost(pd), Ghost(tdg));
    assert(compile::subset::heap_err(pr));
    let Ok(pi) = pr else {
        return;
    };
    assert(compile::subset::same_program(&pd, &pi));
    let li = lead_of(&f.ir);
    proof {
        crate::direct::lemma_lead_possessed(
            cg_pcre2_syntax::subset::pat_otoks(pattern@, options.options),
            crate::direct::possess_opts(options),
        );
        broadcast use vstd::array::group_array_axioms;

        assert(ld.units@ =~= li.units@);
        assert(ld.want@ =~= li.want@);
        assert(ld.mask@ =~= li.mask@);
        assert(ld.wide@ =~= li.wide@);
        assert(ld.units =~= li.units);
        assert(ld.want =~= li.want);
        assert(ld.mask =~= li.mask);
        assert(ld.wide =~= li.wide);
        assert(ld == li);
    }
    // The fast tier's start bitmap: outside UCP, where the direct emit
    // takes the pattern, the study's is the direct emit's.
    if options.options & crate::options::UCP == 0 {
        proof {
            lemma_run_plain(&f.ir);
            lemma_no_utf(options.options, cg_pcre2_syntax::subset::pre_opts(pattern@, options.options));
            cg_pcre2_syntax::subset::lemma_seq_no_not(&f.ir);
            crate::analysis::study::bits::lemma_smap(&f.ir, options);
            crate::analysis::study::bits::lemma_sq_bits_poss(
                cg_pcre2_syntax::subset::pat_otoks(pattern@, options.options),
                crate::direct::possess_opts(options),
            );
        }
        if let Ok(mut st) = basic_info(&f.ir, options, U::WIDTH) {
            let sb = crate::analysis::study::start_bitmap(&f.ir, options, &mut st, &f.written, U::WIDTH);
            assert(compile::subset::heap_err(sb));
            proof {
                lemma_same_bitmap(sb, bd, crate::analysis::study::start_map(&f.ir, options));
            }
            assert(sb matches Ok(b) ==> b == bd);
        }
    }
    if let Ok(ii) = basic_info(&f.ir, options, U::WIDTH) {
        let id = run_info_of(options);
        assert(id == ii);
    }
    if let Ok(nt) = name_table::<U>(&f.ir) {
        assert(nt@.len() == 0);
    }
    let hv = has_verb(&f.ir);
    proof {
        lemma_run_nodes(&f.ir);
    }
    assert(!hv);
    assert(!f.ir.facts.has_recursion && !f.ir.facts.not_empty && !f.ir.facts.not_empty_at_start);
    let fast = fast_ok::<U>(&f.ir, options);
    // `compile`'s decision, made before auto-possessification, is this one.
    assert(f.fast == fast);
    assert(fast == (U::WIDTH == Width::W8 && options.options & crate::options::AUTO_CALLOUT == 0
        && (options.newline == 1 || options.newline == 2 || options.newline == 6)
        && options.recursion_guard is None && options.max_pattern_compiled_length == crate::options::UNSET));
}

/// DE1 item 1's program, for a front's IR of a sequence the direct emit
/// takes (`pd` its program, with the tables `t`): the IR path's VM
/// compile of it, with the same tables, is `pd` by value, and fails only
/// for want of memory. Verified, never run.
#[cfg(verus_keep_ghost)]
#[allow(dead_code)]
fn ir_program_is_direct<U: CodeUnit>(pattern: &[U], options: &CompileOptions, ir: &Ir, Ghost(pd): Ghost<vm::Program<U>>, Ghost(tdg): Ghost<Tables>) -> (r: Result<
    vm::Program<U>,
    CompileError,
>)
    requires
        options.tables is None,
        tdg.spec_is_default(),
        ir.wf(),
        cg_pcre2_syntax::ir::sets_wf(ir.nodes@),
        run_ir(ir, options),
        cg_pcre2_syntax::subset::ir_rseq_toks(ir) == crate::direct::direct_toks(pattern@, options),
        cg_pcre2_syntax::subset::rseq_pattern(pattern@),
        cg_pcre2_syntax::subset::seq_options(
            cg_pcre2_syntax::subset::pre_opts(pattern@, options.options),
            options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR,
        ),
        crate::direct::direct_program(&pd, crate::direct::direct_toks(pattern@, options), options, tdg),
        cg_pcre2_syntax::subset::seq_checks(options.options, options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR, options.newline),
        pattern@.len() <= options.max_pattern_length,
        pattern@.len() < compile::subset::SEQ_MAX,
        U::WIDTH == Width::W8,
        crate::direct::rep_bound(cg_pcre2_syntax::subset::pat_otoks(pattern@, options.options)),
        cg_pcre2_syntax::subset::case_ok(pattern@, cg_pcre2_syntax::subset::pre_opts(pattern@, options.options)),
    ensures
        compile::subset::heap_err(r),
        r matches Ok(pi) ==> compile::subset::same_program(&pd, &pi),
{
    proof {
        cg_pcre2_syntax::subset::lemma_pat_otoks_len(pattern@, options.options);
        cg_pcre2_syntax::subset::lemma_rseq_pseq(ir);
        cg_pcre2_syntax::subset::lemma_pre_options(pattern@, options.options, options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR);
    }
    let settings = Settings { tables: tables_of(options), recursion_guard: None, ordered: false };
    let pr = compile::compile::<U>(ir, &settings);
    assert(compile::subset::heap_err(pr));
    let Ok(pi) = pr else {
        return pr;
    };
    proof {
        crate::tables::Tables::lemma_default_view(&tdg);
        crate::tables::Tables::lemma_default_view(&settings.tables);
        assert(pd.lists@ =~= pi.lists@);
        assert(pd.sets@ =~= pi.sets@);
        assert(pd.verb_names@ =~= pi.verb_names@);
        assert(pd.callouts@ =~= pi.callouts@);
        assert(pd.names@ =~= pi.names@);
        assert(pd.newline == pi.newline);
        assert(pd.insts@ == pi.insts@);
        assert(pd.captures == pi.captures && pd.regs == pi.regs);
        assert(pd.utf == pi.utf && pd.ucp == pi.ucp && pd.bsr == pi.bsr);
        assert(pd.compile_options == pi.compile_options && pd.extra_options == pi.extra_options);
        assert(pd.tables@ == pi.tables@);
        assert(compile::subset::lit_values(&pd) == compile::subset::lit_values(&pi));
        assert(pd.literals@.len() == pi.literals@.len()) by {
            assert(compile::subset::lit_values(&pd).len() == pd.literals@.len());
            assert(compile::subset::lit_values(&pi).len() == pi.literals@.len());
        }
        assert forall|i: int| 0 <= i < pd.literals@.len() implies (#[trigger] pd.literals@[i])@ == pi.literals@[i]@ by {
            let a = pd.literals@[i]@;
            let b = pi.literals@[i]@;
            assert(compile::subset::lit_values(&pd)[i] == compile::subset::lit_values(&pi)[i]);
            assert(compile::subset::unit_values(a) == compile::subset::unit_values(b));
            assert(a.len() == b.len());
            assert forall|j: int| 0 <= j < a.len() implies a[j] == b[j] by {
                assert(compile::subset::unit_values(a)[j] == compile::subset::unit_values(b)[j]);
                U::lemma_value_injective(a[j], b[j]);
            }
            assert(a =~= b);
        }
        assert(compile::subset::class_values(&pd) == compile::subset::class_values(&pi));
        assert(pd.classes@.len() == pi.classes@.len()) by {
            assert(compile::subset::class_values(&pd).len() == pd.classes@.len());
            assert(compile::subset::class_values(&pi).len() == pi.classes@.len());
        }
        assert forall|i: int| 0 <= i < pd.classes@.len() implies compile::subset::same_class(#[trigger] pd.classes@[i], pi.classes@[i]) by {
            assert(compile::subset::class_values(&pd)[i] == compile::subset::class_values(&pi)[i]);
            compile::subset::lemma_class_view_eq(pd.classes@[i], pi.classes@[i]);
        }
        assert(compile::subset::same_program(&pd, &pi));
    }
    Ok(pi)
}

/// DE1 item 22, the grouped direct emit's equivalence
/// (verus/theorems/DE1.md): for a pattern [`crate::direct::grp::compile`]
/// takes, the IR path's front and VM compile, with the same tables, give
/// the same program, by value ([`ir_program_is_grouped`]); the same facts
/// ([`basic_info`] is [`grun_info`] of its groups), lead ([`lead_of`]),
/// empty name table and IR bits; a fast-tier compile ([`fast_ok`]) under
/// the settings [`compile_direct`] checks; and, outside UCP, the same
/// start bitmap. Both then run [`finish_tail`] on equal arguments.
/// Verified, never run: it is the statement.
#[cfg(verus_keep_ghost)]
#[allow(dead_code)]
fn grouped_emit_is_the_full_compile<U: CodeUnit>(pattern: &[U], options: &CompileOptions)
    requires
        options.tables is None,
{
    let td = tables_of(options);
    let ghost tdg = td;
    let Some((pd, ld, bd)) = crate::direct::grp::compile::<U>(pattern, options, td) else {
        return;
    };
    let ghost c = options.options;
    let ghost ts = cg_pcre2_syntax::subset::pat_gtoks(pattern@, 0, c);
    let ghost on = crate::direct::possess_opts(options);
    let ghost ps = compile::gseq::gpossessed(ts, on);
    // The IR path fails, if it does, only for want of memory.
    let fr = front_in::<U>(pattern, options, true);
    assert(compile::subset::heap_err(fr));
    let Ok(f) = fr else {
        return;
    };
    proof {
        use_type_invariant(&f);
        compile::gseq::lemma_gpossessed_ncap(ts, on);
    }
    let pr = ir_program_is_grouped(pattern, options, &f.ir, Ghost(pd), Ghost(tdg));
    assert(compile::subset::heap_err(pr));
    let Ok(pi) = pr else {
        return;
    };
    assert(compile::subset::same_program(&pd, &pi));
    // The lead: the grouped emit's is `glead_chars` of the elements, the
    // IR path's of the possessed ones, which are the same.
    let li = lead_of(&f.ir);
    proof {
        cg_pcre2_syntax::subset::lemma_anc_ends_from(pattern@, 0, c);
        assert(anc_ends(ts));
        lemma_glead_possessed(ts, on);
        broadcast use vstd::array::group_array_axioms;

        assert(ld.units@ =~= li.units@);
        assert(ld.want@ =~= li.want@);
        assert(ld.mask@ =~= li.mask@);
        assert(ld.wide@ =~= li.wide@);
        assert(ld.units =~= li.units);
        assert(ld.want =~= li.want);
        assert(ld.mask =~= li.mask);
        assert(ld.wide =~= li.wide);
        assert(ld == li);
    }
    // The start bitmap, outside UCP: the study's of the IR is its
    // elements', the possessed ones' the same as the written ones'.
    if options.options & crate::options::UCP == 0 {
        proof {
            crate::direct::grp_wf::lemma_gplain(&f.ir);
            crate::analysis::study::bits::lemma_gmap(&f.ir, options);
            crate::analysis::study::bits::lemma_tok_bits_poss(ts, on);
        }
        if let Ok(mut st) = basic_info(&f.ir, options, U::WIDTH) {
            let sb = crate::analysis::study::start_bitmap(&f.ir, options, &mut st, &f.written, U::WIDTH);
            assert(compile::subset::heap_err(sb));
            proof {
                lemma_same_bitmap(sb, bd, crate::analysis::study::start_map(&f.ir, options));
            }
            assert(sb matches Ok(b) ==> b == bd);
        }
    }
    if let Ok(ii) = basic_info(&f.ir, options, U::WIDTH) {
        let id = grun_info_of(options, pd.captures);
        assert(id == ii);
    }
    if let Ok(nt) = name_table::<U>(&f.ir) {
        assert(nt@.len() == 0);
    }
    let hv = has_verb(&f.ir);
    proof {
        lemma_gnodes(&f.ir);
    }
    assert(!hv);
    assert(!f.ir.facts.has_recursion && !f.ir.facts.not_empty && !f.ir.facts.not_empty_at_start);
    let fast = fast_ok::<U>(&f.ir, options);
    // `compile`'s decision, made before auto-possessification, is this one.
    assert(f.fast == fast);
    assert(fast == (U::WIDTH == Width::W8 && options.options & crate::options::AUTO_CALLOUT == 0
        && (options.newline == 1 || options.newline == 2 || options.newline == 6)
        && options.recursion_guard is None && options.max_pattern_compiled_length == crate::options::UNSET));
}

/// DE1 item 22's program, for a front's IR of a pattern the grouped
/// direct emit takes (`pd` its program, with the tables `tdg`): the IR
/// path's VM compile of it, with the same tables, is `pd` by value, and
/// fails only for want of memory. Verified, never run.
#[cfg(verus_keep_ghost)]
#[allow(dead_code)]
fn ir_program_is_grouped<U: CodeUnit>(pattern: &[U], options: &CompileOptions, ir: &Ir, Ghost(pd): Ghost<vm::Program<U>>, Ghost(tdg): Ghost<Tables>) -> (r: Result<
    vm::Program<U>,
    CompileError,
>)
    requires
        options.tables is None,
        tdg.spec_is_default(),
        ir.wf(),
        cg_pcre2_syntax::ir::sets_wf(ir.nodes@),
        gseq_accepted(pattern@, options),
        grun_ir(ir, options),
        cg_pcre2_syntax::subset::ir_cgtoks(ir) == compile::gseq::gpossessed(
            cg_pcre2_syntax::subset::pat_gtoks(pattern@, 0, options.options),
            crate::direct::possess_opts(options),
        ),
        crate::direct::grp::gprogram(
            &pd,
            compile::gseq::gpossessed(cg_pcre2_syntax::subset::pat_gtoks(pattern@, 0, options.options), crate::direct::possess_opts(options)),
            options,
            tdg,
        ),
    ensures
        compile::subset::heap_err(r),
        r matches Ok(pi) ==> compile::subset::same_program(&pd, &pi),
{
    let ghost ts = cg_pcre2_syntax::subset::pat_gtoks(pattern@, 0, options.options);
    let ghost ps = compile::gseq::gpossessed(ts, crate::direct::possess_opts(options));
    proof {
        assert(ps.len() == ts.len());
        assert(compile::gseq::gseq_ir::<U>(ir));
        compile::gseq::lemma_gpossessed_ncap(ts, crate::direct::possess_opts(options));
        assert(ir.captures as int == cg_pcre2_syntax::subset::ncap(ts));
        assert(ir.captures <= crate::vm::verify::MAX_CAPTURES);
        assert(1 <= ir.newline <= 6);
        assert(cg_pcre2_syntax::subset::ir_gfacts(ir));
    }
    let settings = Settings { tables: tables_of(options), recursion_guard: None, ordered: false };
    let pr = compile::compile::<U>(ir, &settings);
    assert(compile::subset::heap_err(pr));
    let Ok(pi) = pr else {
        return pr;
    };
    proof {
        crate::tables::Tables::lemma_default_view(&tdg);
        crate::tables::Tables::lemma_default_view(&settings.tables);
        assert(compile::gseq::ges(ir) == compile::gseq::wrap(ps));
        assert(pd.lists@ =~= pi.lists@);
        assert(pd.sets@ =~= pi.sets@);
        assert(pd.verb_names@ =~= pi.verb_names@);
        assert(pd.callouts@ =~= pi.callouts@);
        assert(pd.names@ =~= pi.names@);
        assert(pd.newline == pi.newline);
        assert(pd.insts@ == pi.insts@);
        assert(pd.captures == pi.captures && pd.regs == pi.regs);
        assert(pd.utf == pi.utf && pd.ucp == pi.ucp && pd.bsr == pi.bsr);
        assert(pd.compile_options == pi.compile_options && pd.extra_options == pi.extra_options);
        assert(pd.tables@ == pi.tables@);
        assert(compile::subset::lit_values(&pd) == compile::subset::lit_values(&pi));
        assert(pd.literals@.len() == pi.literals@.len()) by {
            assert(compile::subset::lit_values(&pd).len() == pd.literals@.len());
            assert(compile::subset::lit_values(&pi).len() == pi.literals@.len());
        }
        assert forall|i: int| 0 <= i < pd.literals@.len() implies (#[trigger] pd.literals@[i])@ == pi.literals@[i]@ by {
            let a = pd.literals@[i]@;
            let b = pi.literals@[i]@;
            assert(compile::subset::lit_values(&pd)[i] == compile::subset::lit_values(&pi)[i]);
            assert(compile::subset::unit_values(a) == compile::subset::unit_values(b));
            assert(a.len() == b.len());
            assert forall|j: int| 0 <= j < a.len() implies a[j] == b[j] by {
                assert(compile::subset::unit_values(a)[j] == compile::subset::unit_values(b)[j]);
                U::lemma_value_injective(a[j], b[j]);
            }
            assert(a =~= b);
        }
        assert(compile::subset::class_values(&pd) == compile::subset::class_values(&pi));
        assert(pd.classes@.len() == pi.classes@.len()) by {
            assert(compile::subset::class_values(&pd).len() == pd.classes@.len());
            assert(compile::subset::class_values(&pi).len() == pi.classes@.len());
        }
        assert forall|i: int| 0 <= i < pd.classes@.len() implies compile::subset::same_class(#[trigger] pd.classes@[i], pi.classes@[i]) by {
            assert(compile::subset::class_values(&pd)[i] == compile::subset::class_values(&pi)[i]);
            compile::subset::lemma_class_view_eq(pd.classes@[i], pi.classes@[i]);
        }
        assert(compile::subset::same_program(&pd, &pi));
    }
    Ok(pi)
}

/// DE1 item 19, a direct emit's tier-up (verus/theorems/DE1.md): for a
/// pattern the direct emit takes, [`front_kept`] with the direct emit's
/// possessive repeats ([`crate::direct::compile_possess`]) gives the IR
/// of [`front`]'s tokens (item 1's), whose VM compile is, by value, the
/// copy ([`VerifiedProgram::copy`]) of the fast tier's verified program,
/// and [`finish_kept`] keeps that copy rather than compiling again (its
/// anchoring test passes). Both tier-ups then run [`finish_tail`] on
/// equal programs and arguments (item 4). Verified, never run: it is the
/// statement.
#[cfg(verus_keep_ghost)]
#[allow(dead_code)]
fn tier_up_kept_is_the_full_compile<U: CodeUnit>(pattern: &[U], options: &CompileOptions)
    requires
        options.tables is None,
{
    let td = tables_of(options);
    let ghost tdg = td;
    let Some((pd, _, _, possess)) = crate::direct::compile_possess::<U>(pattern, options, td) else {
        return;
    };
    proof {
        let ts = cg_pcre2_syntax::subset::pat_otoks(pattern@, options.options);
        crate::direct::lemma_pat_pieces(pattern@, cg_pcre2_syntax::subset::pre_len(pattern@), cg_pcre2_syntax::subset::pre_opts(pattern@, options.options));
        cg_pcre2_syntax::subset::lemma_pat_otoks_len(pattern@, options.options);
        crate::direct::lemma_possessed_pieces(ts, crate::direct::possess_opts(options));
        crate::direct::lemma_seq_wf(&pd, crate::direct::direct_toks(pattern@, options), options, tdg);
    }
    // The tier-up's front fails, if it does, only for want of memory.
    let fr = front_kept::<U>(pattern, options, possess, false);
    assert(compile::subset::heap_err(fr));
    let Ok(f) = fr else {
        return;
    };
    proof {
        use_type_invariant(&f);
    }
    let pr = ir_program_is_direct(pattern, options, &f.ir, Ghost(pd), Ghost(tdg));
    assert(compile::subset::heap_err(pr));
    let Ok(pi) = pr else {
        return;
    };
    proof {
        vm::verify::lemma_classes_sorted_rangeless(pd.classes@);
    }
    // The fast tier's verified program (`finish_tail`'s), and the copy the
    // tier-up keeps.
    let Ok(vd) = vm::verify::verify_compiled(pd, options.optimization_flags & crate::options::OPTIM_AUTO_POSSESS != 0) else {
        return;
    };
    let Some(w) = vd.copy() else {
        return;
    };
    proof {
        lemma_same_programs(&vd.program(), &w.program(), &pi);
    }
    assert(compile::subset::same_program(&w.program(), &pi));
    if let Ok(ii) = basic_info(&f.ir, options, U::WIDTH) {
        assert(!(w.program().compile_options & crate::options::ANCHORED != 0 && ii.all_options & crate::options::ANCHORED == 0));
    }
}

/// DE1 item 23, the grouped direct emit's tier-up (verus/theorems/DE1.md):
/// for a pattern the grouped direct emit takes, [`front_kept`] with its
/// possessive repeated pieces, read off the kept copy of its verified
/// program as [`tier_mask`] reads them
/// ([`crate::direct::grp_mask::mask_of`]), gives the IR of [`front`]'s
/// elements (item 22's), whose VM compile is,
/// by value, the copy ([`VerifiedProgram::copy`]) of the fast tier's
/// verified program, and [`finish_kept`] keeps that copy rather than
/// compiling again (its anchoring test passes). Verified, never run: it is
/// the statement.
#[cfg(verus_keep_ghost)]
#[allow(dead_code)]
fn grouped_tier_up_kept_is_the_full_compile<U: CodeUnit>(pattern: &[U], options: &CompileOptions)
    requires
        options.tables is None,
{
    let td = tables_of(options);
    let ghost tdg = td;
    let Some((pd, _, _)) = crate::direct::grp::compile::<U>(pattern, options, td) else {
        return;
    };
    let ghost pdg = pd;
    proof {
        vm::verify::lemma_classes_sorted_rangeless(pd.classes@);
    }
    // The fast tier's verified program (`finish_tail`'s), and the copy the
    // tier-up keeps.
    let Ok(vd) = vm::verify::verify_compiled(pd, options.optimization_flags & crate::options::OPTIM_AUTO_POSSESS != 0) else {
        return;
    };
    let Some(w) = vd.copy() else {
        return;
    };
    // The tier-up reads the mask off that copy (`tier_mask`).
    let possess = crate::direct::grp_mask::mask_of(w.as_program().insts.as_slice());
    proof {
        let ps = compile::gseq::gpossessed(
            cg_pcre2_syntax::subset::pat_gtoks(pattern@, 0, options.options),
            crate::direct::possess_opts(options),
        );
        assert(w.program().insts@ == compile::gseq::gprog(ps));
        assert(crate::direct::grp::gmask_is(ps, possess));
    }
    // The tier-up's front fails, if it does, only for want of memory.
    let fr = front_kept::<U>(pattern, options, possess, true);
    assert(compile::subset::heap_err(fr));
    let Ok(f) = fr else {
        return;
    };
    proof {
        use_type_invariant(&f);
    }
    let pr = ir_program_is_grouped(pattern, options, &f.ir, Ghost(pdg), Ghost(tdg));
    assert(compile::subset::heap_err(pr));
    let Ok(pi) = pr else {
        return;
    };
    proof {
        lemma_same_programs(&vd.program(), &w.program(), &pi);
    }
    assert(compile::subset::same_program(&w.program(), &pi));
    if let Ok(ii) = basic_info(&f.ir, options, U::WIDTH) {
        assert(!(w.program().compile_options & crate::options::ANCHORED != 0 && ii.all_options & crate::options::ANCHORED == 0));
    }
}

/// Two programs the same as one are the same.
proof fn lemma_same_programs<U>(a: &vm::Program<U>, b: &vm::Program<U>, c: &vm::Program<U>)
    requires
        compile::subset::same_program(a, b),
        compile::subset::same_program(a, c),
    ensures
        compile::subset::same_program(b, c),
{
    assert forall|i: int| 0 <= i < b.classes@.len() implies compile::subset::same_class(#[trigger] b.classes@[i], c.classes@[i]) by {
        assert(compile::subset::same_class(a.classes@[i], b.classes@[i]));
        assert(compile::subset::same_class(a.classes@[i], c.classes@[i]));
    }
    assert forall|i: int| 0 <= i < b.literals@.len() implies (#[trigger] b.literals@[i])@ == c.literals@[i]@ by {
        assert(a.literals@[i]@ == b.literals@[i]@);
        assert(a.literals@[i]@ == c.literals@[i]@);
    }
}

/// Two start bitmaps of the same characters are the same: the study's,
/// if it is made, and the direct emit's.
proof fn lemma_same_bitmap(
    sb: Result<Option<[u8; 32]>, CompileError>,
    bd: Option<[u8; 32]>,
    m: Option<ISet<u32>>,
)
    requires
        sb matches Ok(b) ==> crate::analysis::study::bitmap_is(b, None, m),
        crate::analysis::study::bitmap_is(bd, None, m),
    ensures
        sb matches Ok(b) ==> b == bd,
{
    if let Ok(Some(x)) = sb {
        let y = bd->Some_0;
        let s = m->Some_0;
        assert forall|c: u32| c < 256 implies (#[trigger] compile::subset::bit_set(x, c) <==> compile::subset::bit_set(y, c)) by {
            assert(compile::subset::bit_set(x, c) <==> s.contains(c));
            assert(compile::subset::bit_set(y, c) <==> s.contains(c));
        }
        compile::subset::lemma_bits_eq(x, y);
    }
}

/// A compile up to the passes that only read the IR ([`front`]): the IR
/// after auto-possessification, the repeats that were possessive before
/// it (the study's), and the linear engine's lowering, made before it.
#[derive(Debug)]
pub(crate) struct Front {
    ir: Ir,
    written: WrittenPossessive,
    pending: Option<Pending>,
    /// The tables the pending check lowered over, which [`finish`]
    /// compiles with.
    tables: Tables,
    /// The compile takes the fast tier ([`fast_ok`]): no pending check,
    /// which only the tier-up's compile reads ([`front_in`]).
    fast: bool,
    /// Auto-possessification may have run out of upstream's call budget
    /// ([`crate::analysis::possess::run_width`]), so no repeat is
    /// `declined` ([`vm::verify::verify_compiled`], #2240).
    spent: bool,
}

impl Front {
    /// What [`finish`] needs of a front, whoever kept it: the lowering
    /// checked the IR before auto-possessification, which changed only
    /// repeats' greed (UB1 item 5), and lowered a UCP `\b` as ASCII's
    /// only over the front's tables with ASCII's word characters
    /// (`linear::lower::word_ascii`).
    #[verifier::type_invariant]
    spec fn inv(&self) -> bool {
        &&& self.ir.wf()
        // No IR node has two parents (#1168): lowering's `tree`, which
        // auto-possessification keeps, so PW7's and PW10's bounds are in
        // the arena's length.
        &&& cg_pcre2_syntax::ir::tree(self.ir.nodes@)
        // Lowering's class sets are normalized, which auto-possessification
        // keeps, so the compile's classes are sorted (#2335).
        &&& cg_pcre2_syntax::ir::sets_wf(self.ir.nodes@)
        &&& (self.pending matches Some(p) ==> p.ready() && crate::analysis::possess::same_but_greed(&p.checked(), &self.ir))
        &&& (self.pending matches Some(p) ==> (p.spec_facts().ascii_only ==> crate::linear::word_ascii(&self.tables)))
    }
}

/// `t` are the compile context's tables, or the default ones
/// ([`tables_of`]'s postcondition).
spec fn tables_from(options: &CompileOptions, t: &Tables) -> bool {
    &&& (options.tables is None ==> t.spec_is_default())
    &&& (options.tables matches Some(b) ==> t@ == (*b)@)
}

/// The compile context's tables, or the default ones.
pub(crate) fn tables_of(options: &CompileOptions) -> (r: Tables)
    ensures
        options.tables is None ==> r.spec_is_default(),
        options.tables matches Some(t) ==> r@ == (*t)@,
{
    match &options.tables {
        Some(t) => Tables::from_bytes(t),
        None => Tables::builtin(),
    }
}

/// Parses and lowers `pattern`, lowers it for the linear engine, then
/// auto-possessifies it (`analysis::run_width`'s first pass). The linear
/// engine's lowering comes before auto-possessification, so every
/// possessive repeat it sees was written so, then is checked against the
/// repeats the pass changed (design 4.4); it is 8-bit only (design 4.9
/// rule 6).
fn front<U: CodeUnit>(pattern: &[U], options: &CompileOptions) -> (r: Result<Front, CompileError>)
    ensures
        r matches Ok(f) ==> (run_accepted(pattern@, options) ==> run_ir(&f.ir, options)
            && cg_pcre2_syntax::subset::ir_rseq_toks(&f.ir) == crate::direct::direct_toks(pattern@, options)),
        run_accepted(pattern@, options) ==> compile::subset::heap_err(r),
        r matches Ok(f) ==> (gseq_accepted(pattern@, options) ==> grun_ir(&f.ir, options) && cg_pcre2_syntax::subset::ir_cgtoks(&f.ir)
            == compile::gseq::gpossessed(
            cg_pcre2_syntax::subset::pat_gtoks(pattern@, 0, options.options),
            crate::direct::possess_opts(options),
        )),
        gseq_accepted(pattern@, options) ==> compile::subset::heap_err(r),
        r matches Ok(f) ==> tables_from(options, &f.tables),
{
    front_in::<U>(pattern, options, false)
}

/// [`front`], and with `tiered` the fast tier's decision ([`fast_ok`],
/// `Front::fast`): a fast-tier front skips the pending check, which only
/// the tier-up's compile reads, and that compile makes its own front
/// ([`tier_up`]). The decision reads the IR before
/// auto-possessification, which changes only repeats' greed.
fn front_in<U: CodeUnit>(pattern: &[U], options: &CompileOptions, tiered: bool) -> (r: Result<Front, CompileError>)
    ensures
        r matches Ok(f) ==> (run_accepted(pattern@, options) ==> run_ir(&f.ir, options)
            && cg_pcre2_syntax::subset::ir_rseq_toks(&f.ir) == crate::direct::direct_toks(pattern@, options)),
        run_accepted(pattern@, options) ==> compile::subset::heap_err(r),
        r matches Ok(f) ==> (gseq_accepted(pattern@, options) ==> grun_ir(&f.ir, options) && cg_pcre2_syntax::subset::ir_cgtoks(&f.ir)
            == compile::gseq::gpossessed(
            cg_pcre2_syntax::subset::pat_gtoks(pattern@, 0, options.options),
            crate::direct::possess_opts(options),
        )),
        gseq_accepted(pattern@, options) ==> compile::subset::heap_err(r),
        r matches Ok(f) ==> tables_from(options, &f.tables),
        r matches Ok(f) ==> f.fast == (tiered && fast_ok_spec::<U>(&f.ir, options)),
{
    let mut ir = parse_and_lower(pattern, options)?;
    let ghost ir0 = ir;
    let tables = tables_of(options);
    let fast = tiered && fast_ok::<U>(&ir, options);
    let pending = if !fast && U::WIDTH == Width::W8 && options.extra_options & CG_PCRE2_EXTRA_NO_LINEAR == 0 {
        pending_of(&ir, &tables)
    } else {
        None
    };
    let written = WrittenPossessive::of(&ir)?;
    let ghost norep = forall|j: int| 0 <= j < ir.nodes@.len() ==> !(#[trigger] ir.nodes@[j].kind is Repeat);
    proof {
        if run_accepted(pattern@, options) && !norep {
            lemma_front_bounds(&ir, pattern@, options);
        }
        if gseq_accepted(pattern@, options) {
            lemma_gfront_bounds(&ir, pattern@, options);
        }
    }
    let spent = crate::analysis::possess::run_width(&mut ir, options, U::WIDTH)?;
    proof {
        if run_accepted(pattern@, options) {
            if norep {
                lemma_front_norep(&ir0, &ir, options);
            } else {
                lemma_front_rep(&ir0, &ir, options);
            }
        }
        if gseq_accepted(pattern@, options) {
            lemma_gfront(&ir0, &ir, options);
        }
        lemma_fast_ok_greed::<U>(&ir0, &ir, options);
        crate::analysis::possess::lemma_greed_tree(&ir0, &ir);
        crate::analysis::possess::lemma_greed_sets(&ir0, &ir);
    }
    Ok(Front { ir, written, pending, tables, fast, spent })
}

/// [`front`] for a direct emit's tier-up: the repeats
/// auto-possessification makes possessive are set from `possess`, the
/// direct emit's decisions ([`crate::direct::compile_possess`]), when it
/// has one for each repeat; otherwise, and with no `possess`, [`front`]'s
/// pass decides them. `grouped` says the mask is the grouped emit's
/// ([`crate::direct::grp_mask::mask_of`]), set on the IR's item
/// repeats ([`crate::analysis::possess::set_possessive_g`]). With the
/// direct emit's `possess` ([`crate::direct::mask_is`], or
/// [`crate::direct::grp::gmask_is`] when `grouped`) it is [`front`]'s IR, by
/// its tokens or its elements.
fn front_kept<U: CodeUnit>(pattern: &[U], options: &CompileOptions, possess: crate::direct::Mask, grouped: bool) -> (r: Result<
    Front,
    CompileError,
>)
    ensures
        r matches Ok(f) ==> (!grouped && run_accepted(pattern@, options) && crate::direct::mask_is(
            crate::direct::direct_toks(pattern@, options),
            possess,
        ) ==> run_ir(&f.ir, options) && cg_pcre2_syntax::subset::ir_rseq_toks(&f.ir) == crate::direct::direct_toks(pattern@, options)),
        run_accepted(pattern@, options) ==> compile::subset::heap_err(r),
        r matches Ok(f) ==> (grouped && gseq_accepted(pattern@, options) && crate::direct::grp::gmask_is(
            compile::gseq::gpossessed(
                cg_pcre2_syntax::subset::pat_gtoks(pattern@, 0, options.options),
                crate::direct::possess_opts(options),
            ),
            possess,
        ) ==> grun_ir(&f.ir, options) && cg_pcre2_syntax::subset::ir_cgtoks(&f.ir) == compile::gseq::gpossessed(
            cg_pcre2_syntax::subset::pat_gtoks(pattern@, 0, options.options),
            crate::direct::possess_opts(options),
        )),
        gseq_accepted(pattern@, options) ==> compile::subset::heap_err(r),
        r matches Ok(f) ==> tables_from(options, &f.tables),
{
    let Some((mask, n)) = possess else {
        return front::<U>(pattern, options);
    };
    let mut ir = parse_and_lower(pattern, options)?;
    let ghost ir0 = ir;
    let tables = tables_of(options);
    let pending = if U::WIDTH == Width::W8 && options.extra_options & CG_PCRE2_EXTRA_NO_LINEAR == 0 {
        pending_of(&ir, &tables)
    } else {
        None
    };
    let written = WrittenPossessive::of(&ir)?;
    let ghost norep = forall|j: int| 0 <= j < ir.nodes@.len() ==> !(#[trigger] ir.nodes@[j].kind is Repeat);
    proof {
        if run_accepted(pattern@, options) && !norep {
            lemma_front_bounds(&ir, pattern@, options);
        }
        if gseq_accepted(pattern@, options) {
            lemma_gfront_bounds(&ir, pattern@, options);
        }
    }
    let set = if grouped {
        crate::analysis::possess::set_possessive_g(&mut ir, mask, n, Ghost(crate::direct::possess_opts(options)))
    } else {
        crate::analysis::possess::set_possessive(&mut ir, mask, n, Ghost(crate::direct::possess_opts(options)))
    };
    // The direct emits' repeats are decided within upstream's call budget
    // (`POSSESS_MAX`, `grp_common::Budget`), so a mask set spent none.
    let spent = if set {
        note_mask_set();
        false
    } else {
        crate::analysis::possess::run_width(&mut ir, options, U::WIDTH)?
    };
    proof {
        crate::analysis::possess::lemma_greed_tree(&ir0, &ir);
        crate::analysis::possess::lemma_greed_sets(&ir0, &ir);
        if run_accepted(pattern@, options) && !grouped {
            if norep {
                lemma_front_norep(&ir0, &ir, options);
            } else if !set || crate::direct::mask_is(crate::direct::direct_toks(pattern@, options), possess) {
                assert(crate::analysis::possess::possess_on(&ir0, options) == crate::direct::possess_opts(options));
                lemma_front_rep(&ir0, &ir, options);
            }
        }
        if gseq_accepted(pattern@, options) && grouped && (!set || crate::direct::grp::gmask_is(
            compile::gseq::gpossessed(
                cg_pcre2_syntax::subset::pat_gtoks(pattern@, 0, options.options),
                crate::direct::possess_opts(options),
            ),
            possess,
        )) {
            assert(crate::analysis::possess::possess_on(&ir0, options) == crate::direct::possess_opts(options));
            lemma_gfront(&ir0, &ir, options);
        }
    }
    Ok(Front { ir, written, pending, tables, fast: false, spent })
}

/// A sequence of pieces the direct emit takes, lowered, with a repeat:
/// auto-possessification decides its repeats
/// ([`crate::analysis::possess::possess_seq`]).
proof fn lemma_front_bounds<U: CodeUnit>(ir: &Ir, pattern: Seq<U>, options: &CompileOptions)
    requires
        run_accepted(pattern, options),
        run_lowered(ir, options),
        cg_pcre2_syntax::subset::ir_rseq_toks(ir) == cg_pcre2_syntax::subset::pat_otoks(pattern, options.options),
        exists|j: int| 0 <= j < ir.nodes@.len() && #[trigger] ir.nodes@[j].kind is Repeat,
    ensures
        crate::analysis::possess::possess_seq(ir, U::WIDTH),
{
    cg_pcre2_syntax::subset::lemma_pat_otoks_len(pattern, options.options);
    cg_pcre2_syntax::subset::lemma_pre_options(pattern, options.options, options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR);
}

/// Auto-possessification leaves a lowered sequence with no repeat node as
/// it is.
proof fn lemma_front_norep(a: &Ir, b: &Ir, options: &CompileOptions)
    requires
        run_lowered(a, options),
        forall|j: int| 0 <= j < a.nodes@.len() ==> !(#[trigger] a.nodes@[j].kind is Repeat),
        crate::analysis::possess::same_but_greed(a, b),
        b.options == a.options,
        b.wf(),
    ensures
        run_ir(b, options),
        cg_pcre2_syntax::subset::ir_rseq_toks(b) == cg_pcre2_syntax::subset::possessed(
            cg_pcre2_syntax::subset::ir_rseq_toks(a),
            crate::direct::possess_opts(options),
        ),
{
    cg_pcre2_syntax::subset::lemma_rseq_seq(a);
    crate::analysis::possess::lemma_run_unchanged(a, b);
    lemma_greed_shapes(a, b);
    crate::analysis::study::bits::lemma_rlit_keep(a, b);
    assert forall|k: int| 0 <= k < b.nodes@.len() implies #[trigger] cg_pcre2_syntax::subset::case_node(b, k) by {
        assert(!(a.nodes@[k].kind is Repeat));
        assert(b.nodes@[k] == a.nodes@[k]);
        assert(cg_pcre2_syntax::subset::case_node(a, k));
    }
    let ts = cg_pcre2_syntax::subset::ir_rseq_toks(a);
    assert(cg_pcre2_syntax::subset::ir_rseq_toks(b) == ts);
    assert(!cg_pcre2_syntax::subset::toks_rep(ts)) by {
        if cg_pcre2_syntax::subset::toks_rep(ts) {
            let j = choose|j: int| 0 <= j < ts.len() && #[trigger] ts[j] is Rep;
            let r = a.root.spec_index() as int;
            if let ir::NodeKind::Concat(items) = &a.nodes@[r].kind {
                assert(items@[j].spec_index() < a.nodes@.len()) by {
                    assert(cg_pcre2_syntax::subset::ir_piece_at(a, items@[j].spec_index() as int));
                }
                assert(!(a.nodes@[items@[j].spec_index() as int].kind is Repeat));
            } else {
                assert(!(a.nodes@[r].kind is Repeat));
            }
        }
    }
    cg_pcre2_syntax::subset::lemma_possessed_frame(ts, crate::direct::possess_opts(options));
}

/// Auto-possessification keeps a sequence's class shapes as
/// [`cg_pcre2_syntax::subset::shapes_ok`] says: it changes repeats only, and
/// a class node is no repeat.
proof fn lemma_greed_shapes(a: &Ir, b: &Ir)
    requires
        crate::analysis::possess::same_but_greed(a, b),
        cg_pcre2_syntax::subset::shapes_ok(a.nodes@, a.class_shapes@),
    ensures
        cg_pcre2_syntax::subset::shapes_ok(b.nodes@, b.class_shapes@),
{
    let sh = a.class_shapes@;
    assert(b.class_shapes@ == sh);
    assert forall|i: int| 0 <= i < sh.len() implies (#[trigger] sh[i]).0.spec_index() < b.nodes@.len()
        && cg_pcre2_syntax::subset::gshape(sh[i].1) && cg_pcre2_syntax::subset::shape_node(b.nodes@, sh[i]) by {
        let x = sh[i].0.spec_index() as int;
        assert(cg_pcre2_syntax::subset::shape_node(a.nodes@, sh[i]));
        if cg_pcre2_syntax::subset::partner_shape(sh[i].1) || sh[i].1 == ir::ClassShape::Type(ir::CharType::Digit) {
            assert(!(a.nodes@[x].kind is Repeat));
            assert(b.nodes@[x] == a.nodes@[x]);
        }
    }
    assert forall|k: int| 0 <= k < b.nodes@.len() && #[trigger] cg_pcre2_syntax::subset::ir_dig(&b.nodes@[k]) implies exists|i: int|
        0 <= i < sh.len() && (#[trigger] sh[i]).0.spec_index() == k && sh[i].1 == ir::ClassShape::Type(ir::CharType::Digit) by {
        assert(!(b.nodes@[k].kind is Repeat));
        assert(!(a.nodes@[k].kind is Repeat));
        assert(b.nodes@[k] == a.nodes@[k]);
        assert(cg_pcre2_syntax::subset::ir_dig(&a.nodes@[k]));
    }
    assert forall|k: int| 0 <= k < b.nodes@.len() && #[trigger] cg_pcre2_syntax::subset::pair_node(b.nodes@[k]) implies exists|i: int|
        0 <= i < sh.len() && (#[trigger] sh[i]).0.spec_index() == k && cg_pcre2_syntax::subset::partner_shape(sh[i].1) by {
        assert(!(b.nodes@[k].kind is Repeat));
        assert(!(a.nodes@[k].kind is Repeat));
        assert(b.nodes@[k] == a.nodes@[k]);
        assert(cg_pcre2_syntax::subset::pair_node(a.nodes@[k]));
    }
}

/// Auto-possessification of a lowered sequence it decides keeps it one,
/// of the possessed tokens.
proof fn lemma_front_rep(a: &Ir, b: &Ir, options: &CompileOptions)
    requires
        run_lowered(a, options),
        crate::analysis::possess::same_but_greed(a, b),
        b.options == a.options,
        b.wf(),
        crate::analysis::possess::possess_seq(a, Width::W8) ==> cg_pcre2_syntax::subset::ir_is_rseq(b)
            && cg_pcre2_syntax::subset::ir_rseq_toks(b) == cg_pcre2_syntax::subset::possessed(
            cg_pcre2_syntax::subset::ir_rseq_toks(a),
            crate::analysis::possess::possess_on(a, options),
        ),
        crate::analysis::possess::possess_seq(a, Width::W8),
    ensures
        run_ir(b, options),
        cg_pcre2_syntax::subset::ir_rseq_toks(b) == cg_pcre2_syntax::subset::possessed(
            cg_pcre2_syntax::subset::ir_rseq_toks(a),
            crate::direct::possess_opts(options),
        ),
{
    assert(crate::analysis::possess::possess_on(a, options) == crate::direct::possess_opts(options));
    lemma_greed_shapes(a, b);
    crate::analysis::study::bits::lemma_rlit_keep(a, b);
    assert forall|k: int| 0 <= k < b.nodes@.len() implies #[trigger] cg_pcre2_syntax::subset::case_node(b, k) by {
        assert(b.nodes@[k].options == a.nodes@[k].options);
        assert(cg_pcre2_syntax::subset::case_node(a, k));
        if !(a.nodes@[k].kind is Repeat) {
            assert(b.nodes@[k] == a.nodes@[k]);
        }
    }
}

/// A pattern of alternatives and groups of the grouped stage proofs
/// ([`gseq_accepted`]), lowered: auto-possessification decides its repeats
/// ([`crate::analysis::possess::possess_gseq`]), within the call budget
/// by its elements (`lemma_gseq_budget`).
proof fn lemma_gfront_bounds<U: CodeUnit>(ir: &Ir, pattern: Seq<U>, options: &CompileOptions)
    requires
        gseq_accepted(pattern, options),
        grun_ir(ir, options),
        cg_pcre2_syntax::subset::ir_cgtoks(ir) == cg_pcre2_syntax::subset::pat_gtoks(pattern, 0, options.options),
    ensures
        crate::analysis::possess::possess_gseq(ir, U::WIDTH),
{
    crate::analysis::possess::lemma_gseq_budget(ir);
    // Under NEWLINE_NUL the pattern has no anchor, so its IR no `$`.
    if options.newline == 6 {
        crate::analysis::possess::gwalk::lemma_no_anc_node(ir);
    }
}

/// Auto-possessification of a lowered pattern of alternatives and groups
/// it decides keeps it one, of the possessed elements.
proof fn lemma_gfront(a: &Ir, b: &Ir, options: &CompileOptions)
    requires
        grun_ir(a, options),
        crate::analysis::possess::same_but_greed(a, b),
        b.options == a.options,
        b.wf(),
        crate::analysis::possess::possess_gseq(a, Width::W8) ==> cg_pcre2_syntax::subset::ir_is_cgseq(b)
            && cg_pcre2_syntax::subset::ir_cgtoks(b) == compile::gseq::gpossessed(
            cg_pcre2_syntax::subset::ir_cgtoks(a),
            crate::analysis::possess::possess_on(a, options),
        ),
        crate::analysis::possess::possess_gseq(a, Width::W8),
    ensures
        grun_ir(b, options),
        cg_pcre2_syntax::subset::ir_cgtoks(b) == compile::gseq::gpossessed(
            cg_pcre2_syntax::subset::ir_cgtoks(a),
            crate::direct::possess_opts(options),
        ),
{
    assert(crate::analysis::possess::possess_on(a, options) == crate::direct::possess_opts(options));
    crate::analysis::study::bits::lemma_lit_keep(a, b);
    // The same capturing groups, numbered the same: only repeats changed.
    compile::gseq::lemma_gpossessed_ncap(cg_pcre2_syntax::subset::ir_cgtoks(a), crate::direct::possess_opts(options));
    lemma_igcaps_greed(a.nodes@, b.nodes@, a.root.spec_index() as int, 2);
    lemma_greed_shapes(a, b);
    assert forall|k: int| 0 <= k < b.nodes@.len() implies #[trigger] cg_pcre2_syntax::subset::case_node(b, k) by {
        assert(b.nodes@[k].options == a.nodes@[k].options);
        assert(cg_pcre2_syntax::subset::case_node(a, k));
        if !(a.nodes@[k].kind is Repeat) {
            assert(b.nodes@[k] == a.nodes@[k]);
        }
    }
}

/// Nodes the same but for repeats' greed, number the same capturing
/// groups ([`cg_pcre2_syntax::subset::igcaps`]): a repeat's are its
/// group's, if it repeats one.
proof fn lemma_igcaps_greed(a: Seq<ir::Node>, b: Seq<ir::Node>, k: int, c: int)
    requires
        b.len() == a.len(),
        forall|j: int| 0 <= j < a.len() ==> ((#[trigger] b[j]).kind is Repeat) == (a[j].kind is Repeat),
        forall|j: int| 0 <= j < a.len() && !(#[trigger] a[j].kind is Repeat) ==> b[j] == a[j],
        forall|j: int| 0 <= j < a.len() && (#[trigger] a[j].kind is Repeat) ==> b[j].kind->Repeat_0.child == a[j].kind->Repeat_0.child,
    ensures
        cg_pcre2_syntax::subset::igcaps(b, k, c) == cg_pcre2_syntax::subset::igcaps(a, k, c),
    decreases k, c, 0int,
{
    if 0 <= k < a.len() && 0 <= c <= 2 {
        if a[k].kind is Repeat {
            assert(b[k].kind is Repeat);
            if c >= 1 {
                lemma_igcaps_greed(a, b, k, c - 1);
            } else {
                let ch = a[k].kind->Repeat_0.child.spec_index() as int;
                assert(b[k].kind->Repeat_0.child == a[k].kind->Repeat_0.child);
                if ch < k && !(a[ch].kind is Repeat) {
                    assert(b[ch] == a[ch]);
                }
                if cg_pcre2_syntax::subset::igrp(a, k) {
                    lemma_igcaps_greed(a, b, cg_pcre2_syntax::subset::igrch(a, k), 2);
                }
            }
        } else {
            assert(b[k] == a[k]);
            if c == 2 && a[k].kind is Alternation {
                lemma_igcapss_greed(a, b, a[k].kind->Alternation_0@, k, 1);
            } else if c >= 1 && a[k].kind is Concat {
                lemma_igcapss_greed(a, b, a[k].kind->Concat_0@, k, 0);
            } else if c >= 1 {
                lemma_igcaps_greed(a, b, k, c - 1);
            } else if a[k].kind is Group || a[k].kind is Capture {
                let ch = cg_pcre2_syntax::subset::igch(a[k].kind);
                if ch < k {
                    lemma_igcaps_greed(a, b, ch, 2);
                }
            }
        }
    }
}

/// [`lemma_igcaps_greed`] for a chain of subtrees.
proof fn lemma_igcapss_greed(a: Seq<ir::Node>, b: Seq<ir::Node>, ids: Seq<ir::NodeId>, hi: int, c: int)
    requires
        b.len() == a.len(),
        forall|j: int| 0 <= j < a.len() ==> ((#[trigger] b[j]).kind is Repeat) == (a[j].kind is Repeat),
        forall|j: int| 0 <= j < a.len() && !(#[trigger] a[j].kind is Repeat) ==> b[j] == a[j],
        forall|j: int| 0 <= j < a.len() && (#[trigger] a[j].kind is Repeat) ==> b[j].kind->Repeat_0.child == a[j].kind->Repeat_0.child,
    ensures
        cg_pcre2_syntax::subset::igcapss(b, ids, hi, c) == cg_pcre2_syntax::subset::igcapss(a, ids, hi, c),
    decreases hi, c, ids.len(),
{
    if ids.len() > 0 {
        lemma_igcapss_greed(a, b, ids.drop_last(), hi, c);
        let x = ids.last().spec_index() as int;
        if x < hi {
            lemma_igcaps_greed(a, b, x, c);
        }
    }
}

/// The compile from a [`front`] on: the study and the literal facts
/// (`analysis::run_width`'s passes after auto-possessification, unless
/// `fast`), the VM compile, the size limit, verification, the driver's
/// facts, and the linear engine (unless `fast`). With `fast` the study
/// runs only for the start bitmap (`study::start_bitmap`), and the program
/// keeps nothing for its tier-up, which makes a front from the pattern and
/// calls this on it without `fast`: the VM program is the same, as the
/// passes left out only read the IR. Without `fast`, `made` says whether the compile makes the
/// start-of-match facts from the program ([`made_facts`]).
fn finish<U: CodeUnit>(pattern: &[U], front: Front, options: &CompileOptions, fast: bool, made: bool, ordered: bool) -> (r: Result<
    Compiled<U>,
    CompileError,
>)
    ensures
        r matches Ok(c) ==> c.info.size <= options.max_pattern_compiled_length,
        r matches Ok(c) ==> c.program.anchoring_in_facts(),
        r matches Ok(c) ==> c.program.vm_linked(),
{
    proof {
        use_type_invariant(&front);
    }
    let ir = front.ir;
    let written = front.written;
    let pending = front.pending;
    // The tables the pending check lowered over, which the program is
    // compiled with ([`Program::vm_words`]).
    let tables = front.tables;
    let spent = front.spent;
    let name_table = name_table::<U>(&ir)?;
    let mut info = basic_info(&ir, options, U::WIDTH)?;
    // The literal facts come below, for a pattern that runs on the VM alone
    // (the linear engine's are left to its prefilter's build).
    if !fast {
        crate::analysis::study::run_width(&ir, options, &mut info, &written, U::WIDTH)?;
    }
    // The linear engine keeps the tables to lower the pattern on first use.
    let linear_tables = if pending.is_some() && !fast {
        Some(tables.copy())
    } else {
        None
    };

    let settings = Settings { tables, recursion_guard: compile::clone_guard(&options.recursion_guard), ordered };
    // PW7's bound in the arena's length holds for this compile (#1168).
    assert(cg_pcre2_syntax::ir::tree(ir.nodes@));
    let mut prog = compile::compile::<U>(&ir, &settings)?;
    // The pattern keeps the program: without the room the compiler
    // reserved past its instructions (#2539).
    let ghost compiled = prog;
    vm::verify::fit_insts(&mut prog);
    proof {
        vm::verify::lemma_fit_insts(&compiled, &prog);
        compile::lemma_lead_same(&ir, compiled, prog);
        assert(prog.classes@ == compiled.classes@ && prog.literals@ == compiled.literals@ && prog.sets@ == compiled.sets@);
        if pending is Some && pending->Some_0.spec_facts().ascii_only {
            crate::linear::lemma_word_ascii_view(&settings.tables, &prog.tables);
        }
    }
    let bits = IrBits {
        has_verb: has_verb(&ir),
        has_recursion: ir.facts.has_recursion,
        not_empty: ir.facts.not_empty,
        not_empty_at_start: ir.facts.not_empty_at_start,
        reorders: !ordered && shared_behind(&ir),
    };
    let lead = lead_of(&ir);
    let rest = if fast {
        // A fast-tier compile reports its full compile's start bitmap
        // (`PCRE2_INFO_FIRSTBITMAP`, which the C API keeps in the code
        // block's tail, so the tail is a function of the pattern whatever
        // the tier): the study without its minimum length, on facts of its
        // own.
        let mut studied = basic_info(&ir, options, U::WIDTH)?;
        // A pattern that starts with a literal has none with the built-in
        // tables (`study::lit_start`), so the study is skipped.
        // One that starts with a class has that class's characters
        // (`study::class_start_of`).
        let bitmap = if options.tables.is_none() && crate::analysis::study::lit_start_of(&ir) {
            None
        } else if let Some(b) = crate::analysis::study::class_start_of(&ir, options, U::WIDTH) {
            Some(b)
        } else {
            crate::analysis::study::start_bitmap(&ir, options, &mut studied, &written, U::WIDTH)?
        };
        // Under `PCRE2_MATCH_INVALID_UTF` the start of line and the
        // anchoring the study gives a leading `.*` are observable: `.*`
        // cannot cross an invalid unit, so a later fragment's start can
        // match where the study's rule never tries (CT1.md item 4, #1198).
        // The study above made the full compile's decisions, so the fast
        // tier's driver takes them too.
        if options.options & crate::options::MATCH_INVALID_UTF != 0 {
            if matches!(studied.first_code_type, crate::options::CodeUnitKind::StartOfLine) {
                info.first_code_type = crate::options::CodeUnitKind::StartOfLine;
            }
            if studied.all_options & crate::options::ANCHORED != 0 {
                let ghost before = info.all_options;
                info.all_options |= crate::options::ANCHORED;
                proof {
                    assert(before & 0x8000_0000u32 != 0 ==> (before | 0x8000_0000u32) & 0x8000_0000u32 != 0) by (bit_vector);
                }
            }
        }
        Rest::Fast { bitmap, direct: None }
    } else {
        Rest::Full { ir, pending, linear_tables, made: made && made_by_study(&info, options) }
    };
    finish_tail(pattern, TailProgram::Compiled(prog), info, name_table, bits, lead, options, spent, rest)
}

/// Whether the pending check lowered a UCP `\b` or `\B` as ASCII's
/// (`linear::Facts::ascii_only`), for which [`finish_kept`] compiles
/// again.
fn seam_pending(pending: &Option<Pending>) -> (r: bool)
    ensures
        !r ==> (pending matches Some(p) ==> !p.spec_facts().ascii_only),
{
    match pending {
        Some(p) => p.ascii_only(),
        None => false,
    }
}

/// A direct emit's tier-up from [`front_kept`]'s front: [`finish`]
/// without `fast`, with the VM program the direct emit made (`verified`, a
/// copy of the fast tier's), which is the one [`finish`] would compile
/// from this front ([`tier_up_kept_is_the_full_compile`],
/// verus/theorems/DE1.md item 19), so it is neither compiled nor verified
/// again. The study, the lead and the linear engine still read the
/// front's IR. A program anchored where the front's facts are not, and
/// one whose linear engine would read a UCP `\b` as ASCII's (UB1, whose
/// seam lemmas ask for the compiler's provenance map, which a kept
/// program has none of: [`Program::vm_seam_linked`]), neither of which a
/// direct emit's is (it takes no pattern under UCP), are compiled again
/// ([`finish`]). `made` is [`finish`]'s. The kept program's decoded
/// repeats were marked `declined` with the call budget unspent, as a
/// direct emit's repeats are decided within it ([`compile_direct`],
/// [`compile_grouped`]).
fn finish_kept<U: CodeUnit>(
    pattern: &[U],
    front: Front,
    options: &CompileOptions,
    verified: VerifiedProgram<U>,
    made: bool,
) -> (r: Result<
    Compiled<U>,
    CompileError,
>)
    ensures
        r matches Ok(c) ==> c.info.size <= options.max_pattern_compiled_length,
        r matches Ok(c) ==> c.program.anchoring_in_facts(),
{
    proof {
        use_type_invariant(&front);
    }
    let ir = front.ir;
    let written = front.written;
    let pending = front.pending;
    let tables = front.tables;
    let spent = front.spent;
    let name_table = name_table::<U>(&ir)?;
    let mut info = basic_info(&ir, options, U::WIDTH)?;
    if verified.as_program().compile_options & crate::options::ANCHORED != 0 && info.all_options & crate::options::ANCHORED == 0
        || seam_pending(&pending) {
        return finish(pattern, Front { ir, written, pending, tables, fast: false, spent }, options, false, made, false);
    }
    crate::analysis::study::run_width(&ir, options, &mut info, &written, U::WIDTH)?;
    let linear_tables = if pending.is_some() {
        Some(tables)
    } else {
        None
    };
    let bits = IrBits {
        has_verb: has_verb(&ir),
        has_recursion: ir.facts.has_recursion,
        not_empty: ir.facts.not_empty,
        not_empty_at_start: ir.facts.not_empty_at_start,
        reorders: shared_behind(&ir),
    };
    let lead = lead_of(&ir);
    let made = made && made_by_study(&info, options);
    finish_tail(pattern, TailProgram::Kept(verified), info, name_table, bits, lead, options, spent, Rest::Full { ir, pending, linear_tables, made })
}

/// What the end of a compile reads of the IR: whether it has a verb, a
/// recursion, and the `(*NOTEMPTY)` items. The direct emit, which makes
/// no IR, gives the IR path's values (verus/theorems/DE1.md).
struct IrBits {
    has_verb: bool,
    has_recursion: bool,
    not_empty: bool,
    not_empty_at_start: bool,
    /// [`Program::reorders`]: none from a direct emit, which takes no
    /// lookbehind.
    reorders: bool,
}

/// What a compile keeps once it has its program: a fast-tier program's
/// start bitmap, and, for a direct emit's, what its tier-up keeps of it
/// ([`Direct`]); or the full
/// compile's inputs to the linear engine, and whether it makes the
/// start-of-match facts from the program ([`made_facts`]).
// Unboxed: it lives for one call.
#[allow(clippy::large_enum_variant)]
enum Rest {
    Fast { bitmap: Option<[u8; 32]>, direct: Option<Direct> },
    Full { ir: Ir, pending: Option<Pending>, linear_tables: Option<Tables>, made: bool },
}

/// The VM program a compile hands [`finish_tail`]: one the compiler just
/// made ([`finish`], [`compile_direct`]), which it verifies, or the
/// verified copy a direct emit's tier-up keeps ([`finish_kept`]). One
/// argument of either kind, so that `finish_tail` is one function whose
/// callers' arguments are read where they lie: handing them on by value
/// to a further call copies them first.
// Unboxed: it lives for one call, and a box would allocate and copy the
// kept program on every tier-up.
#[allow(clippy::large_enum_variant)]
#[verifier::reject_recursive_types(U)]
enum TailProgram<U> {
    Compiled(vm::Program<U>),
    Kept(VerifiedProgram<U>),
}

impl<U> TailProgram<U> {
    /// The program.
    spec fn program(&self) -> vm::Program<U> {
        match self {
            TailProgram::Compiled(p) => *p,
            TailProgram::Kept(v) => v.program(),
        }
    }

    /// The program, of either kind.
    #[inline(always)]
    fn as_program(&self) -> (r: &vm::Program<U>)
        ensures
            *r == self.program(),
    {
        match self {
            TailProgram::Compiled(p) => p,
            TailProgram::Kept(v) => v.as_program(),
        }
    }
}

/// The end of a compile from its VM program on, shared by [`finish`], the
/// direct emit ([`compile_direct`]) and a direct emit's tier-up
/// ([`finish_kept`]): the size limit and the mark and callout tables,
/// verification (for a program the compiler made), the size limit again
/// with the verifier's side tables, the driver's facts, and the linear
/// engine or the fast tier. `spent` is whether auto-possessification may
/// have run out of upstream's call budget ([`Front::spent`]), for verifying a
/// program the compiler made.
// `match` where clippy wants `Option::map`, which Verus does not take.
#[allow(clippy::too_many_arguments, clippy::manual_map)]
fn finish_tail<U: CodeUnit>(
    pattern: &[U],
    prog: TailProgram<U>,
    info: Info,
    name_table: Box<[U]>,
    bits: IrBits,
    lead: driver::Lead,
    options: &CompileOptions,
    spent: bool,
    rest: Rest,
) -> (r: Result<Compiled<U>, CompileError>)
    requires
        prog matches TailProgram::Compiled(p) ==> (vm::verify::wf(&p) && vm::verify::pos_regs_fit(&p)
            && vm::verify::classes_sorted(p.classes@)),
        prog.program().compile_options & crate::options::ANCHORED != 0 ==> info.all_options & crate::options::ANCHORED != 0,
        rest matches Rest::Full { ir, .. } ==> ir.wf(),
        rest matches Rest::Full { ir, .. } ==> cg_pcre2_syntax::ir::tree(ir.nodes@),
        rest matches Rest::Full { pending, .. } ==> (pending matches Some(p) ==> p.ready()),
        prog is Compiled ==> (rest matches Rest::Full { ir, pending, .. } ==> (pending matches Some(p) ==> compiled_from(
            p.checked(),
            ir,
            prog.program(),
        ))),
        // A kept program has no provenance map: kept only for a pattern
        // whose linear engine reads no UCP `\b` as ASCII's ([`finish_kept`]).
        prog is Kept ==> (rest matches Rest::Full { pending, .. } ==> (pending matches Some(p) ==> !p.spec_facts().ascii_only)),
        // The pending check lowered a UCP `\b` as ASCII's only over tables
        // with ASCII's word characters, the compiled program's own ([`finish`]).
        prog is Compiled ==> (rest matches Rest::Full { pending, .. } ==> (pending matches Some(p) ==> (p.spec_facts().ascii_only
            ==> crate::linear::word_ascii(&prog.program().tables)))),
    ensures
        r matches Ok(c) ==> c.info.size <= options.max_pattern_compiled_length,
        r matches Ok(c) ==> c.program.anchoring_in_facts(),
        prog is Compiled || rest is Fast ==> (r matches Ok(c) ==> c.program.vm_linked()),
{
    let ghost tp = prog.program();
    let ghost compiled = prog is Compiled;
    let mut info = info;
    let fast = matches!(rest, Rest::Fast { .. });
    let too_big = CompileError { code: codes::ERROR_PATTERN_COMPILED_SIZE_TOO_BIG, offset: 0 };
    // The size limit and the tables come before verification, as upstream
    // checks the limit before it allocates the compiled pattern: a program
    // over the limit reports the size error, whatever memory is left.
    let p = prog.as_program();
    let size = compile::compiled_size(p, name_table.len().saturating_mul(size_of::<U>()));
    let tables = if size > options.max_pattern_compiled_length {
        Err(too_big)
    } else {
        match mark_table(p) {
            Ok(m) => match vm::callout::string_table(p.callouts.as_slice(), pattern) {
                Ok(t) => Ok((m, t)),
                Err(code) => Err(CompileError { code, offset: 0 }),
            },
            Err(e) => Err(e),
        }
    };
    // One exit for the three errors, so the program is dropped in one place.
    let ((marks, mark_offsets), callout_strings) = tables?;
    // The compiler's program is well formed and fits the position-register
    // table (`compile::compile`'s postcondition), so verifying it can only
    // run out of memory.
    let verified = match prog {
        TailProgram::Compiled(p) => {
            note_verification();
            // The optimization flags, which the program does not record,
            // for the decoded repeats' `declined` (#2240): none once
            // auto-possessification may have spent upstream's call budget
            // (`spent`), where upstream leaves the repeats it examines
            // after as they were.
            let possess = options.optimization_flags & crate::options::OPTIM_AUTO_POSSESS != 0 && !spent;
            match vm::verify::verify_compiled(p, possess) {
                Ok(v) => v,
                Err(e) => return Err(CompileError { code: e.code, offset: 0 }),
            }
        },
        TailProgram::Kept(v) => {
            note_kept_copy();
            v
        },
    };
    // The limit again with what verification built beside the program,
    // which is bounded by the program's size.
    let size = size.saturating_add(verified.side_size());
    if size > options.max_pattern_compiled_length {
        return Err(too_big);
    }
    info.size = size;
    let callouts_empty = verified.as_program().callouts.is_empty();
    // Skipped start positions are observable through callouts and verbs
    // (architecture 3.3), `(*FAIL)` included.
    let quiet = callouts_empty && !bits.has_verb;
    // Only a quiet pattern's lookbehinds are tried length by length
    // (`compile::adv::order_free`), and then the partial match's compile
    // has the same marks and callouts (none) as this one (#2437).
    let reorders = bits.reorders && quiet;
    // A recursion or subroutine call can loop at one position in an attempt
    // the prefilter would skip, which upstream runs into an error (#383).
    // A fast-tier program has no literal facts to build one from.
    let prefilter_ok = quiet && !bits.has_recursion && !fast;

    let mut facts = PatternFacts::from_info(&info);
    // A fast-tier program that opens with `^` (outside multiline mode) or
    // `\A` matches only at the subject's start, so its searches try the
    // start offset alone, as the full compile's study has them (#1376).
    // The fast compile has no study to say so; `PCRE2_INFO_ALLOPTIONS`
    // still comes from the tier-up.
    if fast && opens_at_start(verified.as_program()) {
        facts.anchored = true;
    }
    facts.notempty = bits.not_empty;
    facts.notempty_atstart = bits.not_empty_at_start;
    let start_opt = driver::StartOpt::new(&facts, &verified);
    // The plain route (proto vmi-entry): no callouts or verbs, no
    // pattern-level anchoring, FIRSTLINE, ENDANCHORED, invalid-UTF
    // matching or offset limit, no CRLF advance, no \\b boundary skip, no
    // memo plan and no limits of its own.
    let plain = {
        let p = verified.as_program();
        let popts = p.compile_options;
        quiet && !facts.anchored
            && popts & (crate::options::FIRSTLINE | crate::options::ENDANCHORED | crate::options::USE_OFFSET_LIMIT) == 0
            && !(p.utf && popts & crate::options::MATCH_INVALID_UTF != 0)
            && (facts.has_cr_or_lf || !matches!(p.newline, vm::Newline::CrLf | vm::Newline::Any | vm::Newline::AnyCrLf))
            && !matches!(p.insts.first(), Some(vm::Inst::WordBoundary { .. }))
            && verified.memo_plan().points() == 0
            && facts.match_limit.is_none() && facts.depth_limit.is_none() && facts.heap_limit.is_none()
    };
    let gate = driver::Gate::new(&facts, &verified, &start_opt, lead, quiet);
    let lean = driver::LeanWords::new(&facts, &verified);
    let req_profile = AtomicU32::new(
        if gate.req.is_some() {
            0
        } else {
            REQ_DECIDED
        },
    );
    let (linear, tier, defer_lit, made_opt) = match rest {
        // The driver's facts above are made without the start bitmap.
        Rest::Fast { bitmap, direct } => {
            info.first_bitmap = bitmap;
            (None, Some(Box::new(Tier::new(direct))), false, None)
        },
        Rest::Full { ir, pending, linear_tables, made } => {
            // The start-of-match facts made from the program (SO1 route
            // B'), each checked over it, where they can change what a
            // search skips and the starts they skip cannot show (`made`
            // holds the tests on the compile's options and study,
            // [`made_by_study`], and on the caller, [`tier_up`]):
            // - the pattern has no callouts or verbs (`quiet`) and no limit
            //   of its own, which an attempt the study's facts let through
            //   could trip (a caller's limit takes the study's per call,
            //   `Program::start_opt_for`);
            // - not in UTF mode, where `start_bits` makes no bitmap, so the
            //   program's facts would lose the study's first units and
            //   bitmaps;
            // - the study has no start units (first code unit or bitmap):
            //   where it has them, the program's are never stronger over the
            //   testinput corpus (verus/theorems/SO1.md's census), so making
            //   them only costs;
            // - the gate is on (its `wt_check` passed), so its minimum
            //   length is checked over the program, which the facts take
            //   rather than run `min_dist` again;
            // - that minimum is the study's: `min_dist` charges a back
            //   reference nothing, so where it is below the study's the
            //   facts would let through attempts upstream never makes
            //   (#1069), and [`made_facts`] keeps the study's required unit
            //   and start-of-line rule. The facts then skip every start the
            //   study's skip (`StartOpt::dominates`, the type invariant of
            //   [`Program`]).
            // Here, in the full compile's arm, so the fast tier's compile
            // runs none of it. Only the values the facts read are passed
            // on: borrowing `facts`, `start_opt` and `gate`, which move into
            // the result below, had LLVM 22 build the program on the stack
            // and copy it out (1184 bytes).
            let made_opt = if made {
                let p = verified.as_program();
                let scope = quiet && p.compile_options & crate::options::NO_START_OPTIMIZE == 0 && !p.utf
                    && facts.match_limit.is_none() && facts.depth_limit.is_none() && facts.heap_limit.is_none()
                    && start_opt.first.is_none() && start_opt.bitmap.is_none();
                if scope && gate.on && gate.min_length >= start_opt.min_length {
                    let o = made_facts(&verified, start_opt.startline, start_opt.req, gate.min_length);
                    proof {
                        if let Some(b) = &o {
                            b.lemma_dominates(start_opt);
                        }
                    }
                    o
                } else {
                    None
                }
            } else {
                None
            };
            // The linear engine cannot call out, so a pattern with callouts
            // (explicit or `PCRE2_AUTO_CALLOUT`) runs on the VM. Start-of-match
            // facts from a `{0}` group's second branch restrict matches the
            // linear engine would find (#272).
            let for_linear = pending.is_some() && callouts_empty && !info.skip_zero_branch;
            // The literal facts are the VM prefilter's only input. A pattern for
            // the linear engine runs on the VM only in TIER's window (whose calls
            // build no prefilter) and in the calls the linear engine sends back, so
            // its facts are left to the prefilter's build, over the IR the linear
            // program keeps ([`Program::prefilter`]). That is this IR with the
            // repeats auto-possessification changed restored, and the facts do
            // not read a repeat's greed.
            let lit_off = literals::off(&ir, options);
            let ghost irg = ir;
            let ghost pend = pending;
            // The IR back for a pattern that runs on the VM alone: no linear
            // program, or one its possessive check refused (`Pending::finish`).
            let (linear, vm_ir) = match (pending, linear_tables) {
                (Some(p), Some(t)) => if for_linear {
                    match finish_linear(p, ir, t) {
                        Ok(l) => (Some(l), None),
                        Err(ir) => (None, Some(*ir)),
                    }
                } else {
                    (None, Some(ir))
                },
                _ => (None, Some(ir)),
            };
            // A pattern that runs on the VM alone makes its facts now, whichever
            // way it got there; one with a linear program leaves them to the
            // prefilter's build.
            match &vm_ir {
                Some(ir) if U::WIDTH == Width::W8 => {
                    info.literals = literals::analyze(ir, options, literals::WORK_LIMIT).literals;
                },
                _ => {},
            }
            let defer_lit = linear.is_some() && !lit_off;
            // The linear engine tries the VM's start positions first (`linear::find`),
            // and checks a costly search's subject for the required unit first, as
            // the VM's driver does (#371), where the unit is confirmed over the
            // VM's program.
            let linear = match linear {
                Some(mut l) => {
                    let p = verified.as_program();
                    l.set_starts(driver::StartOpt::<u8>::from_facts(&facts, &p.tables, p.ucp, p.utf), p.newline, facts.anchored);
                    l.set_program(p);
                    l.prove_required(p, required_bytes(start_opt.req));
                    Some(l)
                },
                None => None,
            };
            proof {
                if linear is Some {
                    assert(pend is Some && linear->Some_0.spec_facts() == pend->Some_0.spec_facts());
                    if compiled {
                        lemma_linked_from(pend->Some_0.checked(), irg, linear->Some_0.spec_facts(), tp);
                        // [`Program::vm_words`].
                        if linear->Some_0.spec_facts().ascii_only {
                            vm::ucp_ascii::lemma_ascii_words_xwd(tp.tables);
                        }
                    }
                }
            }
            (linear, None, defer_lit, made_opt)
        },
    };
    Ok(Compiled {
        program: Program {
            vm: Some(verified),
            facts,
            mark_offsets,
            callout_strings,
            fast: match &linear {
                Some(l) => crate::linear::fast_facts(l, &facts),
                None => crate::linear::fast_none(),
            },
            linear: match linear {
                Some(l) => Some(Box::new(l)),
                None => None,
            },
            quiet,
            prefilter_ok,
            prefilter: empty_prefilter(),
            defer_lit,
            start_opt,
            made_opt,
            gate,
            lean,
            req_profile,
            gate_first: AtomicBool::new(false),
            plain,
            reorders,
        },
        info,
        name_table,
        marks,
        tier,
    })
}

/// The program's first instruction asserts the subject's start: `^`
/// outside multiline mode or `\A`. Every attempt runs it first, so an
/// attempt anywhere else fails at once.
fn opens_at_start<U>(p: &vm::Program<U>) -> (r: bool)
    ensures
        r == (p.insts@.len() > 0 && (p.insts@[0] == vm::Inst::Assert(vm::Anchor::Circ) || p.insts@[0] == vm::Inst::Assert(
            vm::Anchor::SubjectStart,
        ))),
{
    matches!(p.insts.first(), Some(vm::Inst::Assert(vm::Anchor::Circ | vm::Anchor::SubjectStart)))
}

/// The tests on a full compile's options and study for the start-of-match
/// facts made from the program ([`finish_tail`]), made where the compile
/// reads them rather than in `finish_tail`, which the fast tier's compile
/// runs too: the optimizations are on, and the study's facts do not rule
/// out a start that matches, as upstream's do for a `{0}` group's second
/// branch (#272), where upstream's answer is the study's.
#[inline(always)]
fn made_by_study(info: &Info, options: &CompileOptions) -> bool {
    options.optimization_flags & crate::options::OPTIM_START_OPTIMIZE != 0 && info.all_options
        & crate::options::NO_START_OPTIMIZE == 0 && !info.skip_zero_branch
}

/// The start-of-match facts made from the program `verified`
/// (`driver::StartOpt::from_program`), boxed, for [`finish_tail`], with
/// the study's start-of-line rule `startline` and required unit `req`;
/// none where they would lose either, since the search would then make
/// attempts upstream's does not. Out of line, so a compile that makes
/// none pays only its test.
#[inline(never)]
fn made_facts<U: CodeUnit>(
    verified: &VerifiedProgram<U>,
    startline: bool,
    req: Option<(U, U)>,
    min_length: usize,
) -> (r: Option<Box<driver::StartOpt<U>>>)
    requires
        vm::starts::min_holds(&verified.program(), min_length as int),
    ensures
        r matches Some(o) ==> {
            &&& o.checked_for(verified.program())
            &&& o.min_length == min_length
            &&& (startline ==> o.startline)
            &&& (req is Some ==> o.req == req)
        },
{
    let o = driver::StartOpt::from_program(verified, startline, req, min_length);
    if (startline && !o.startline) || (req.is_some() && o.req.is_none()) {
        None
    } else {
        Some(Box::new(o))
    }
}

// ---------------------------------------------------------------------------
// The compile tier.
//
// A quiet 8-bit pattern (no callouts, verbs or limits of its own; see
// [`fast_ok`]) compiles on a fast tier first: the full compile's VM program
// and start bitmap, with no other study fact, no literal facts and no
// linear engine ([`finish`] with `fast`). Its calls run on that program,
// as the calls of a full compile's TIER window do, until their work passes
// the tier-up budget, a call is partial, the subject's rest is long, the
// caller's limits are below PHP's defaults, or the VM ends a call with a
// limit error. Then the pattern tiers up once ([`tier_up`]): the full
// compile from the pattern, and every later call runs on it. The fast
// compile keeps no IR: a pattern that never tiers up pays for no more. The budget comes from a per-process reuse score
// ([`reuse_budget`]). `pcre2_pattern_info`'s study facts but the start
// bitmap are the full compile's ([`Regex::info`] tiers the pattern up).

/// A fast-tier pattern's state: its work so far, what its tier-up takes,
/// and the JIT mapper `pcre2_jit_compile` gave before tier-up, for the full
/// compile's.
#[verifier::reject_recursive_types(U)]
pub(crate) struct Tier<U> {
    /// For a direct emit, whose VM program is the full compile's
    /// (verus/theorems/DE1.md), what its tier-up keeps besides a copy of
    /// that program ([`finish_kept`]).
    direct: Option<Direct>,
    /// Holds only the mapper (`Regex::jit_compile`): the fast-tier program
    /// makes no backtracking code, and [`tier_up`] hands the mapper on.
    jit: vm::bt::BtCell<U>,
}

impl<U: CodeUnit> Tier<U> {
    fn new(direct: Option<Direct>) -> Self {
        Tier { direct, jit: vm::bt::new_cell() }
    }

    /// The cell `Regex::jit_compile` records the mapper in.
    pub(crate) fn jit(&self) -> &vm::bt::BtCell<U> {
        &self.jit
    }
}

/// A pattern's tier ([`Regex`]'s): the fast tier's state, and the full
/// compile once it has tiered up. A tier-up whose compile fails (memory
/// ran out) leaves the cell empty: the fast tier's program answers on,
/// and the next call or query that tiers up compiles again.
#[verifier::reject_recursive_types(U)]
pub(crate) struct Tiered<U: CodeUnit> {
    tier: Option<Box<Tier<U>>>,
    up: OnceLock<Box<Compiled<U>>>,
    /// The fast tier's work so far ([`Tier`]'s, kept here so that a call
    /// reads it from the line it reads `up` from, not the tier's box).
    work: AtomicU64,
    /// `pcre2_jit_compile` was asked for (`Regex::jit_compile`): until
    /// then no program of the pattern has a mapper, and a call reads no
    /// ready word ([`Regex::native_ready`]).
    jitted: AtomicBool,
}

impl<U: CodeUnit> Tiered<U> {
    /// A compile's tier: the fast tier's state, if it took the pattern.
    pub(crate) fn of(tier: Option<Box<Tier<U>>>) -> Self {
        Tiered { tier, up: OnceLock::new(), work: AtomicU64::new(0), jitted: AtomicBool::new(false) }
    }

    /// The full compile, once a fast-tier pattern has tiered up.
    #[inline(always)]
    pub(crate) fn upgraded(&self) -> Option<&Compiled<U>> {
        match self.up.get() {
            Some(c) => Some(&**c),
            None => None,
        }
    }

    /// The pattern was compiled on the fast tier.
    pub(crate) closed spec fn spec_fast(&self) -> bool {
        self.tier is Some
    }

    /// The fast tier's state, if the pattern was compiled on it.
    #[inline(always)]
    pub(crate) fn tier(&self) -> (r: Option<&Tier<U>>)
        ensures
            r is Some <==> self.spec_fast(),
    {
        match &self.tier {
            Some(t) => Some(&**t),
            None => None,
        }
    }

    /// The pattern is on the fast tier and has not tiered up.
    pub(crate) fn in_fast_tier(&self) -> bool {
        self.tier.is_some() && self.up.get().is_none()
    }

    /// Whether `pcre2_jit_compile` was asked for ([`Tiered::jitted`]'s
    /// field): a hint, which a call racing the first one may miss and then
    /// runs on the matcher, which answers the same (JS3).
    #[inline(always)]
    pub(crate) fn jitted(&self) -> bool {
        self.jitted.load(Ordering::Relaxed)
    }

    /// Records that `pcre2_jit_compile` was asked for.
    pub(crate) fn set_jitted(&self) {
        self.jitted.store(true, Ordering::SeqCst);
    }

    /// The fast tier's state while the pattern has not tiered up.
    pub(crate) fn fast_state(&self) -> Option<&Tier<U>> {
        match (&self.tier, self.up.get()) {
            (Some(t), None) => Some(&**t),
            _ => None,
        }
    }
}

/// A node [`fast_ok`] takes: no verb, no callout, no `{0}` repeat.
pub(crate) open spec fn fast_kind(kind: ir::NodeKind) -> bool {
    !(kind is Verb) && !(kind is Callout) && !(kind matches ir::NodeKind::Repeat(r) && r.max == Some(0u32))
}

/// [`fast_ok`]'s answer.
pub(crate) open spec fn fast_ok_spec<U: CodeUnit>(ir: &Ir, options: &CompileOptions) -> bool {
    &&& U::WIDTH == Width::W8
    &&& options.options & crate::options::AUTO_CALLOUT == 0
    &&& (ir.newline == 1 || ir.newline == 2 || ir.newline == 6)
    &&& options.recursion_guard is None
    &&& options.max_pattern_compiled_length == crate::options::UNSET
    &&& !ir.facts.has_recursion
    &&& ir.limits.match_limit is None && ir.limits.depth is None && ir.limits.heap is None
    &&& forall|k: int| 0 <= k < ir.nodes@.len() ==> fast_kind(#[trigger] ir.nodes@[k].kind)
}

/// Auto-possessification changes only repeats' greed, which [`fast_ok`]
/// does not read, so [`front_in`] may decide the tier before it.
proof fn lemma_fast_ok_greed<U: CodeUnit>(a: &Ir, b: &Ir, options: &CompileOptions)
    requires
        crate::analysis::possess::same_but_greed(a, b),
    ensures
        fast_ok_spec::<U>(a, options) == fast_ok_spec::<U>(b, options),
{
    assert forall|k: int| 0 <= k < a.nodes@.len() implies fast_kind(#[trigger] a.nodes@[k].kind) == fast_kind(
        b.nodes@[k].kind,
    ) by {
        if a.nodes@[k].kind is Repeat {
            assert(b.nodes@[k].kind is Repeat);
        } else {
            assert(b.nodes@[k] == a.nodes@[k]);
        }
    }
    assert(forall|k: int| 0 <= k < b.nodes@.len() ==> fast_kind(#[trigger] b.nodes@[k].kind) == fast_kind(a.nodes@[k].kind));
}

/// Whether the fast tier takes the lowered pattern: an 8-bit pattern with
/// no `PCRE2_AUTO_CALLOUT`, limits, verbs, callouts, recursions,
/// subroutine calls or `{0}` repeats of its own, under
/// [`tier_settings_ok`]. Verbs and callouts make skipped starts
/// observable, start facts from a `{0}` group's branches restrict
/// upstream's matches (#272), and a recursion can loop at one position in
/// an attempt the study's required unit skips, which upstream never makes
/// and the VM answers with an error (#383): the study's facts decide all
/// three. Under `PCRE2_MATCH_INVALID_UTF` the fast tier takes the study's
/// start of line and anchoring itself ([`finish`], #1198).
// An `if` in the arm, not a match guard, which Verus does not support.
#[allow(clippy::collapsible_match)]
fn fast_ok<U: CodeUnit>(ir: &Ir, options: &CompileOptions) -> (r: bool)
    ensures
        r == fast_ok_spec::<U>(ir, options),
        run_ir(ir, options) ==> r == (U::WIDTH == Width::W8 && options.options & crate::options::AUTO_CALLOUT == 0
            && (options.newline == 1 || options.newline == 2 || options.newline == 6)
            && options.recursion_guard is None && options.max_pattern_compiled_length == crate::options::UNSET),
        grun_ir(ir, options) ==> r == (U::WIDTH == Width::W8 && options.options & crate::options::AUTO_CALLOUT == 0
            && (options.newline == 1 || options.newline == 2 || options.newline == 6)
            && options.recursion_guard is None && options.max_pattern_compiled_length == crate::options::UNSET),
{
    proof {
        if run_ir(ir, options) {
            lemma_run_nodes(ir);
        }
        if grun_ir(ir, options) {
            lemma_gnodes(ir);
        }
    }
    if U::WIDTH != Width::W8 || options.options & crate::options::AUTO_CALLOUT != 0 || !tier_settings_ok(options, ir.newline) {
        return false;
    }
    if ir.facts.has_recursion || ir.limits.match_limit.is_some() || ir.limits.depth.is_some() || ir.limits.heap.is_some() {
        return false;
    }
    let mut i = 0;
    while i < ir.nodes.len()
        invariant
            i <= ir.nodes@.len(),
            forall|k: int| 0 <= k < i ==> fast_kind(#[trigger] ir.nodes@[k].kind),
            run_ir(ir, options) ==> forall|k: int| 0 <= k < ir.nodes@.len() ==> {
                let kind = #[trigger] ir.nodes@[k].kind;
                kind is Literal || kind is CaselessLiteral || kind is AnyChar || kind is AnyNotNewline || kind is Class || kind is Empty || kind is Concat || (kind matches ir::NodeKind::Repeat(r) && r.max != Some(0u32))
            },
            grun_ir(ir, options) ==> gkinds(ir),
        decreases ir.nodes@.len() - i,
    {
        match &ir.nodes[i].kind {
            ir::NodeKind::Verb(_) | ir::NodeKind::Callout(_) => {
                assert(!fast_kind(ir.nodes@[i as int].kind));
                return false;
            },
            ir::NodeKind::Repeat(r) => if r.max == Some(0) {
                assert(!fast_kind(ir.nodes@[i as int].kind));
                return false;
            },
            _ => {},
        }
        i += 1;
    }
    true
}

/// The settings under which a fast-tier program answers as the full
/// compile's:
/// - a newline convention of one unit: under CRLF, ANY and ANYCRLF,
///   upstream's start-of-match skip and its CRLF advance depend on the
///   study's start facts;
/// - no recursion guard of the caller's, which the compiler calls at each
///   nesting level and the tier-up would call again;
/// - no compiled-size limit of the caller's, which the tier-up's compile
///   would check again.
fn tier_settings_ok(options: &CompileOptions, newline: u32) -> (r: bool)
    ensures
        r == ((newline == 1 || newline == 2 || newline == 6) && options.recursion_guard is None
            && options.max_pattern_compiled_length == crate::options::UNSET),
{
    matches!(vm::Newline::from_pcre2(newline), Some(vm::Newline::Lf | vm::Newline::Cr | vm::Newline::Nul))
        && options.recursion_guard.is_none() && options.max_pattern_compiled_length == crate::options::UNSET
}

/// A call's work beyond its subject units: a fast-tier VM call costs about
/// a constant plus one unit a subject unit (keep-churn3: 1.0K + 0.18K a
/// unit).
const CALL_WORK: u64 = 6;

/// The callout flags [`exec_vm`] gives the VM's state on entry, which the
/// driver clears once the call is past its argument, UTF and heap checks
/// (#1766): no value the VM's callout flags take.
const NOT_BEGUN: u32 = u32::MAX;

/// A fast-tier call whose rest of the subject is longer than this tiers
/// up at once.
const TIER_REST: usize = 256;

/// The match limit a fast-tier call runs under, per start position (the
/// driver's count restarts at each), below the caller's: the backstop that
/// keeps a call the full compile's linear engine would answer from
/// backtracking long on the fast tier. A call that reaches it tiers the
/// pattern up and runs again on the full compile, under the caller's
/// limits, so it changes no answer. With [`TIER_REST`], a fast-tier call
/// makes at most about 257K match calls.
const TIER_MATCH_LIMIT: u32 = 1000;

/// The work past which a fast-tier pattern counts as long-lived (where a
/// budget of [`SHORT_WORK`] beats this one on keep-churn3: K=256 and up).
const LONG_WORK: u64 = 2500;

/// The work below which a pattern's tier-up budget made no difference.
const SHORT_WORK: u64 = 400;

/// The process's reuse score, offset by [`SCORE_ZERO`]: -1 for each
/// fast-tier pattern whose work passes [`SHORT_WORK`], and 5 more for each
/// whose work then passes [`LONG_WORK`], within `0..=2 * SCORE_ZERO`. So a
/// pattern whose work ends between the two (where the larger budget wins)
/// counts -1, and a long-lived one +4. A hint: a relaxed atomic
/// whose value no contract reads (S-at1); an update a racing one
/// overwrites is lost.
exec static TIER_SCORE: AtomicU32 = AtomicU32::new(SCORE_ZERO);

/// [`TIER_SCORE`]'s zero.
const SCORE_ZERO: u32 = 32;

/// The score after a pattern's work passes [`LONG_WORK`]: 5 more, at most
/// `2 * SCORE_ZERO`.
fn score_after_long(score: u32) -> (r: u32)
    ensures
        r <= 2 * SCORE_ZERO,
        score <= 2 * SCORE_ZERO - 5 ==> r == score + 5,
{
    if score > 2 * SCORE_ZERO - 5 {
        2 * SCORE_ZERO
    } else {
        score + 5
    }
}

/// The score after a pattern's work passes [`SHORT_WORK`]: 1 less, at
/// least 0.
fn score_after_short(score: u32) -> (r: u32)
    ensures
        r == if score >= 1 { score - 1 } else { 0 },
{
    score.saturating_sub(1)
}

/// The tier-up budget the reuse score picks: [`SHORT_WORK`] while
/// long-lived patterns dominate, else [`LONG_WORK`] (a ski-rental bound:
/// tier-up and the automaton build cost about [`LONG_WORK`] units).
#[inline(always)]
fn reuse_budget() -> u64 {
    if TIER_SCORE.load(Ordering::Relaxed) > SCORE_ZERO {
        SHORT_WORK
    } else {
        LONG_WORK
    }
}

/// Adds `add` to a fast-tier pattern's work, and counts it in the reuse
/// score as its work passes [`SHORT_WORK`] and [`LONG_WORK`]. The work
/// after.
#[inline(always)]
fn add_work<U: CodeUnit>(t: &Tiered<U>, add: u64) -> u64 {
    let old = t.work.fetch_add(add, Ordering::Relaxed);
    let now = old.saturating_add(add);
    if old < SHORT_WORK && now >= SHORT_WORK {
        TIER_SCORE.store(score_after_short(TIER_SCORE.load(Ordering::Relaxed)), Ordering::Relaxed);
    }
    if old < LONG_WORK && now >= LONG_WORK {
        TIER_SCORE.store(score_after_long(TIER_SCORE.load(Ordering::Relaxed)), Ordering::Relaxed);
    }
    now
}

/// A call's tier step, before [`exec_in`]'s dispatch: on a fast-tier
/// pattern that has not tiered up, the fast tier's answer
/// ([`tier_call`]), or `None` once the call has tiered the pattern up; on
/// one that has, its work counts for the reuse score until it counts as
/// long-lived.
#[inline(always)]
fn tier_step<U: CodeUnit>(
    re: &Regex<U>,
    t: &Tier<U>,
    subject: &[U],
    start: usize,
    options: &crate::options::MatchOptions,
    scratch: &mut Scratch,
    ovector: &mut [usize],
) -> (r: Option<Result<MatchOutcome, MatchError>>)
    requires
        start <= subject@.len(),
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
        r is None ==> final(ovector)@ == old(ovector)@,
        r matches Some(Err(e)) ==> !crate::driver::limit_error(e.code),
{
    if re.tiered().up.get().is_some() {
        if re.tiered().work.load(Ordering::Relaxed) < LONG_WORK {
            add_work(re.tiered(), ((subject.len() - start) as u64).saturating_add(CALL_WORK));
        }
        return None;
    }
    tier_call(re, t, subject, start, options, scratch, ovector)
}

/// A call on a fast-tier program that has not tiered up: the VM's answer,
/// or `None` once the call has tiered the pattern up (the caller then runs
/// it on the full compile). A call the VM ends with a limit error runs
/// again on the full compile, so a pathological pattern cannot surface an
/// error the full compile would not (the VM leaves the ovector as the call
/// passed it on a limit error, TI1).
#[inline(never)]
fn tier_call<U: CodeUnit>(
    re: &Regex<U>,
    t: &Tier<U>,
    subject: &[U],
    start: usize,
    options: &crate::options::MatchOptions,
    scratch: &mut Scratch,
    ovector: &mut [usize],
) -> (r: Option<Result<MatchOutcome, MatchError>>)
    requires
        start <= subject@.len(),
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
        r is None ==> final(ovector)@ == old(ovector)@,
        r matches Some(Err(e)) ==> !crate::driver::limit_error(e.code),
{
    let partial = options.options & (crate::options::PARTIAL_HARD | crate::options::PARTIAL_SOFT) != 0;
    // A caller's limit below these (PHP's defaults: pcre.backtrack_limit and
    // pcre.recursion_limit) is one whose exact count matters: tier up.
    let limits = options.limits.match_limit >= 1_000_000 && options.limits.depth_limit >= 100_000
        && options.limits.heap_limit >= crate::defaults::HEAP_LIMIT;
    let rest = subject.len() - start;
    if re.tiered().work.load(Ordering::Relaxed) < reuse_budget() && !partial && limits && rest <= TIER_REST {
        let mut backstop = *options;
        backstop.limits.match_limit = TIER_MATCH_LIMIT;
        let r = exec_vm(re, subject, start, &backstop, scratch, ovector, CalloutRef(None), false, true);
        add_work(re.tiered(), rest as u64 + CALL_WORK);
        match &r {
            Err(e) => if e.code != codes::ERROR_MATCHLIMIT && e.code != codes::ERROR_DEPTHLIMIT && e.code
                != codes::ERROR_HEAPLIMIT {
                return Some(r);
            },
            _ => return Some(r),
        }
        // Tiered up as a query is, so `options` need not live across the
        // VM run: kept in a register, it cost every call before tier-up 4
        // instructions in saves and moves around `plain_route` (LLVM 22).
        // A limited caller is charged the facts here only for a pattern
        // whose first VM run hit the backstop.
        tier_up(re, t, None);
        return None;
    }
    tier_up(re, t, Some(options));
    None
}

/// Tiers a fast-tier pattern up, once: the full compile from the pattern
/// ([`front`], then [`finish`] without `fast`; for a direct emit,
/// [`front_kept`] and [`finish_kept`]), with the JIT mapper the pattern
/// was given. Two racing tier-ups may both
/// compile; the first to set the cell wins, and the other's compile is
/// dropped. A compile that fails (memory ran out) sets nothing, so the
/// fast tier answers on and a later tier-up compiles again. The linear
/// engine's TIER window starts afresh on the full compile.
///
/// The mapper is handed on after the cell is set, to the compile in it
/// (this one or a racing tier-up's), so a `Regex::jit_compile` that
/// recorded it on the fast tier before then is not lost; one that records
/// after checks the cell again itself. A sequentially consistent fence on
/// each side (`hand_on`'s, `jit_compile`'s) makes one of the two see the
/// other.
///
/// `call` is the options of the call that tiers up, or `None` for a
/// query (and for [`tier_call`]'s call whose VM run hit the backstop).
/// The full compile makes the start-of-match facts from the program
/// ([`finish`]'s `made`) only when that call, the first to run on it, can
/// take them ([`made_usable`]): a limited or partial caller (PHP's) is not
/// charged for facts its calls never read, and its pattern keeps the
/// study's for every call. A query makes them. Either way a limited or
/// partial call searches with the study's ([`Program::start_opt_for`]).
#[cold]
#[inline(never)]
pub(crate) fn tier_up<U: CodeUnit>(re: &Regex<U>, t: &Tier<U>, call: Option<&crate::options::MatchOptions>) {
    let tiered = re.tiered();
    if tiered.up.get().is_some() {
        return;
    }
    let made = match call {
        Some(options) => made_usable(options),
        None => true,
    };
    // A direct emit's program is the full compile's: a copy of the fast
    // tier's, with a JIT cell of its own, and its possessive repeats are
    // the direct emit's. Any other fast compile kept nothing.
    let mut c = match (t.direct, kept_program(t, re)) {
        (Some(d), Some(vm)) => match front_kept::<U>(re.pattern(), re.options(), tier_mask(d, &vm), d.grouped) {
            Ok(front) => finish_kept(re.pattern(), front, re.options(), vm, made),
            Err(e) => Err(e),
        },
        _ => match front::<U>(re.pattern(), re.options()) {
            Ok(front) => finish(re.pattern(), front, re.options(), false, made, false),
            Err(e) => Err(e),
        },
    };
    if tier_up_refused() {
        c = Err(heap_failed());
    }
    if let Ok(c) = c {
        let _ = crate::lazy::set(&tiered.up, Box::new(c));
        if let Some(up) = tiered.upgraded() {
            vm::bt::hand_on(&t.jit, up.program.vm.as_ref(), up.program.linear());
        }
    }
}

/// The possessive mask a direct emit's tier-up sets ([`front_kept`]): the
/// sequence emit's, kept with it, or the grouped emit's, read off the kept
/// program `vm` only now ([`crate::direct::grp_mask::mask_of`]), so the
/// grouped compile, which most patterns never tier up from, keeps none.
fn tier_mask<U: CodeUnit>(d: Direct, vm: &VerifiedProgram<U>) -> crate::direct::Mask {
    if d.grouped {
        crate::direct::grp_mask::mask_of(vm.as_program().insts.as_slice())
    } else {
        d.possess()
    }
}

/// The VM program a direct emit's tier-up keeps ([`finish_kept`]): a copy
/// of the fast tier's ([`VerifiedProgram::copy`]); `None` for any other
/// tier-up, and when the copy runs out of memory, so the tier-up compiles
/// it ([`finish`]).
fn kept_program<U: CodeUnit>(t: &Tier<U>, re: &Regex<U>) -> Option<VerifiedProgram<U>> {
    t.direct?;
    match re.program().vm() {
        Some(vm) => vm.copy(),
        None => None,
    }
}

/// Whether the tests make the tier-up's compile fail ([`tier_up`]).
#[cfg(not(test))]
#[inline(always)]
fn tier_up_refused() -> bool {
    false
}

/// Notes, for the tests, a tier-up that keeps the copied program
/// ([`finish_tail`]'s `TailProgram::Kept` arm).
#[cfg(not(test))]
#[inline(always)]
fn note_kept_copy() {}

/// Notes, for the tests, a tier-up front that set a direct emit's mask
/// on the IR rather than deciding the repeats again ([`front_kept`]).
#[cfg(not(test))]
#[inline(always)]
fn note_mask_set() {}

/// Notes, for the tests, a compiled program [`finish_tail`] is about to
/// verify.
#[cfg(not(test))]
#[inline(always)]
fn note_verification() {}


/// A required code unit pair as bytes, for the 8-bit linear engine; `None`
/// for a unit above 255.
fn required_bytes<U: CodeUnit>(req: Option<(U, U)>) -> Option<(u8, u8)> {
    match req {
        Some((a, b)) => match (u8::try_from(a.value()), u8::try_from(b.value())) {
            (Ok(x), Ok(y)) => Some((x, y)),
            _ => None,
        },
        None => None,
    }
}

/// The IR the IR path's front gives a sequence of items under `options`
/// (`cg_pcre2_syntax::subset`): a sequence, with no groups, names, limits or
/// flags, the options, newline and `\R` convention it was compiled with.
pub(crate) open spec fn run_ir(ir: &Ir, options: &CompileOptions) -> bool {
    &&& ir.wf()
    &&& cg_pcre2_syntax::subset::ir_is_rseq(ir)
    &&& cg_pcre2_syntax::subset::ir_seq_facts(ir)
    &&& forall|k: int| 0 <= k < ir.nodes@.len() ==> #[trigger] cg_pcre2_syntax::subset::case_node(ir, k)
    &&& crate::analysis::study::bits::rlit(ir)
    &&& ir.options.compile == options.options
    &&& ir.options.extra == options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR
    &&& ir.newline == options.newline
    &&& ir.bsr == options.bsr
}

/// The IR the IR path's parse and lowering give a sequence of pieces
/// under `options`, before auto-possessification: [`run_ir`], with at
/// most two nodes a piece and the root, and a repeat node only where a
/// piece is repeated.
pub(crate) open spec fn run_lowered(ir: &Ir, options: &CompileOptions) -> bool {
    &&& run_ir(ir, options)
    &&& ir.nodes@.len() <= 2 * cg_pcre2_syntax::subset::ir_rseq_toks(ir).len() + 1
    &&& (exists|k: int| 0 <= k < ir.nodes@.len() && #[trigger] ir.nodes@[k].kind is Repeat) ==> cg_pcre2_syntax::subset::toks_rep(
        cg_pcre2_syntax::subset::ir_rseq_toks(ir),
    )
}

/// A pattern the direct emit takes: a sequence of pieces under options
/// that keep it one.
pub(crate) open spec fn run_pattern<U: CodeUnit>(pattern: Seq<U>, options: &CompileOptions) -> bool {
    &&& cg_pcre2_syntax::subset::rseq_pattern(pattern)
    &&& U::WIDTH == Width::W8
    &&& cg_pcre2_syntax::subset::seq_options(cg_pcre2_syntax::subset::pre_opts(pattern, options.options), options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR)
    &&& cg_pcre2_syntax::subset::case_ok(pattern, cg_pcre2_syntax::subset::pre_opts(pattern, options.options))
    &&& options.tables is None
}

/// A pattern the direct emit takes, with the settings it checks besides
/// ([`crate::direct::compile`]): under them the IR path refuses it only
/// for want of memory, and auto-possessification decides every repeat.
pub(crate) open spec fn run_accepted<U: CodeUnit>(pattern: Seq<U>, options: &CompileOptions) -> bool {
    &&& run_pattern(pattern, options)
    &&& cg_pcre2_syntax::subset::seq_checks(options.options, options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR, options.newline)
    &&& pattern.len() <= options.max_pattern_length
    &&& pattern.len() < compile::subset::SEQ_MAX
    &&& crate::direct::rep_bound(cg_pcre2_syntax::subset::pat_otoks(pattern, options.options))
}

/// The IR the IR path's front gives a pattern of alternatives and groups
/// under `options` (`cg_pcre2_syntax::subset::ir_is_cgseq`): its capturing
/// groups numbered in the order of their `(`, one for each capturing `(`
/// among its elements, with no names, limits or flags, the options,
/// newline and `\R` convention it was compiled with, and a node written
/// caselessly no class.
pub(crate) open spec fn grun_ir(ir: &Ir, options: &CompileOptions) -> bool {
    &&& ir.wf()
    &&& cg_pcre2_syntax::subset::ir_is_cgseq(ir)
    &&& cg_pcre2_syntax::subset::ir_gfacts(ir)
    &&& cg_pcre2_syntax::subset::ir_numbered(ir)
    &&& ir.captures as int == cg_pcre2_syntax::subset::ncap(cg_pcre2_syntax::subset::ir_cgtoks(ir))
    &&& forall|k: int| 0 <= k < ir.nodes@.len() ==> #[trigger] cg_pcre2_syntax::subset::case_node(ir, k)
    &&& crate::analysis::study::bits::lit_all(ir.nodes@)
    &&& ir.options.compile == options.options
    &&& ir.options.extra == options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR
    &&& ir.newline == options.newline
    &&& ir.bsr == options.bsr
}

/// A pattern of alternatives and groups, with an element that is no piece
/// (so no sequence), under options that keep its pieces pieces: the
/// subset the grouped stage proofs cover (DE1 items 11, 12, 15 to 17 and
/// 21), which the grouped direct emit takes (`direct::grp`, item 22). The
/// sequence emit declines it at its first `|`, `(` or `)`.
pub(crate) open spec fn gseq_pattern<U: CodeUnit>(pattern: Seq<U>, options: &CompileOptions) -> bool {
    &&& cg_pcre2_syntax::subset::gpattern(pattern, options.parens_nest_limit as int)
    &&& !cg_pcre2_syntax::subset::rseq_pattern(pattern)
    &&& U::WIDTH == Width::W8
    &&& cg_pcre2_syntax::subset::seq_options(options.options, options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR)
    &&& cg_pcre2_syntax::subset::case_ok(pattern, options.options)
    &&& options.tables is None
    &&& cg_pcre2_syntax::subset::gcap_fit(pattern, options.options)
    &&& options.newline == 6 ==> compile::gseq::noanc(cg_pcre2_syntax::subset::pat_gtoks(pattern, 0, options.options))
}

/// A pattern of alternatives and groups of [`gseq_pattern`], with the
/// settings a direct emit checks besides: under them the IR path refuses it only
/// for want of memory, and auto-possessification decides every repeat
/// (`4 * (2 * E + 1) * R` below 1000,
/// `analysis::possess::lemma_gseq_budget`).
pub(crate) open spec fn gseq_accepted<U: CodeUnit>(pattern: Seq<U>, options: &CompileOptions) -> bool {
    let ts = cg_pcre2_syntax::subset::pat_gtoks(pattern, 0, options.options);
    &&& gseq_pattern(pattern, options)
    &&& cg_pcre2_syntax::subset::seq_checks(options.options, options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR, options.newline)
    &&& pattern.len() <= options.max_pattern_length
    &&& ts.len() < compile::subset::GSEQ_MAX
    &&& 4 * (2 * ts.len() + 1) * compile::gseq::nrep(ts) < 1000
}

/// [`basic_info`] of a sequence's IR ([`run_ir`]).
pub(crate) open spec fn run_info(options: &CompileOptions) -> Info {
    Info {
        all_options: options.options,
        arg_options: options.options,
        extra_options: options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR | options.extra_options & CG_PCRE2_EXTRA_NO_LINEAR,
        backref_max: 0,
        bsr: options.bsr,
        capture_count: 0,
        has_cr_or_lf: false,
        match_limit: None,
        depth_limit: None,
        heap_limit: None,
        name_count: 0,
        name_entry_size: 0,
        newline: options.newline,
        has_backslash_c: false,
        max_lookbehind: 0,
        ..Info::spec_default()
    }
}

/// [`basic_info`] of a pattern of alternatives and groups' IR
/// ([`grun_ir`]) with `n` capturing groups: a sequence's but for the
/// count of groups.
pub(crate) open spec fn grun_info(options: &CompileOptions, n: u32) -> Info {
    Info { capture_count: n, ..run_info(options) }
}

/// [`basic_info`] of a sequence, from its options alone.
fn run_info_of(options: &CompileOptions) -> (r: Info)
    ensures
        r == run_info(options),
{
    Info {
        all_options: options.options,
        arg_options: options.options,
        extra_options: options.extra_options & !CG_PCRE2_EXTRA_NO_LINEAR | options.extra_options & CG_PCRE2_EXTRA_NO_LINEAR,
        backref_max: 0,
        bsr: options.bsr,
        capture_count: 0,
        has_cr_or_lf: false,
        match_limit: None,
        depth_limit: None,
        heap_limit: None,
        name_count: 0,
        name_entry_size: 0,
        newline: options.newline,
        has_backslash_c: false,
        max_lookbehind: 0,
        ..Info::default()
    }
}

/// [`basic_info`] of a pattern of alternatives and groups with `n`
/// capturing groups, from its options and `n` alone.
fn grun_info_of(options: &CompileOptions, n: u32) -> (r: Info)
    ensures
        r == grun_info(options, n),
{
    Info { capture_count: n, ..run_info_of(options) }
}

/// A sequence's IR has no verb, callout, repeat, lookaround or assertion:
/// its nodes are literals, `.` either way, and an `Empty` or `Concat` root.
/// Options `o` without UTF when `p`, `o` with at most `CASELESS` added,
/// has none.
proof fn lemma_no_utf(o: u32, p: u32)
    requires
        p == o || p == o | crate::options::CASELESS,
        p & crate::options::UTF == 0,
    ensures
        o & crate::options::UTF == 0,
{
    assert(crate::options::UTF == 0x0008_0000u32 && crate::options::CASELESS == 0x0000_0008u32);
    assert((o | 0x0000_0008u32) & 0x0008_0000u32 == 0 ==> o & 0x0008_0000u32 == 0) by (bit_vector);
}

/// A sequence's IR is one the study reads as the direct emit's
/// ([`crate::analysis::study::plain_ir`]), its classes of ASCII
/// characters ([`crate::analysis::study::cls_facts`]).
proof fn lemma_run_plain(ir: &Ir)
    requires
        ir.wf(),
        cg_pcre2_syntax::subset::ir_is_rseq(ir),
        cg_pcre2_syntax::subset::ir_seq_facts(ir),
    ensures
        crate::analysis::study::plain_ir(ir),
        crate::analysis::study::cls_facts(ir),
{
    let r = ir.root.spec_index() as int;
    assert forall|k: int| 0 <= k < ir.nodes@.len() implies (#[trigger] ir.nodes@[k].kind matches ir::NodeKind::Class(set)
        ==> cg_pcre2_syntax::subset::ascii_set(&*set)) && !(ir.nodes@[k].kind is Alternation) by {
        if k < r {
            assert(cg_pcre2_syntax::subset::ir_sitem(&ir.nodes@[k]) || cg_pcre2_syntax::subset::ir_rep_at(ir, k));
        } else if k == r && !(ir.nodes@[r].kind is Concat) && !(ir.nodes@[r].kind is Empty) {
            assert(cg_pcre2_syntax::subset::ir_piece_at(ir, r));
        }
    }
    assert forall|k: int| 0 <= k < ir.nodes@.len() implies #[trigger] crate::analysis::study::plain_node(ir.nodes@, k) by {
        if k < r {
            assert(cg_pcre2_syntax::subset::ir_sitem(&ir.nodes@[k]) || cg_pcre2_syntax::subset::ir_rep_at(ir, k));
        } else if let ir::NodeKind::Concat(items) = &ir.nodes@[r].kind {
            assert forall|j: int| 0 <= j < items@.len() implies {
                &&& !(ir.nodes@[(#[trigger] items@[j]).spec_index() as int].kind is Concat)
                &&& !(ir.nodes@[items@[j].spec_index() as int].kind is Empty)
            } by {
                assert(cg_pcre2_syntax::subset::ir_piece_at(ir, items@[j].spec_index() as int));
            }
        } else if !(ir.nodes@[r].kind is Empty) {
            assert(cg_pcre2_syntax::subset::ir_piece_at(ir, r));
        }
    }
}

proof fn lemma_run_nodes(ir: &Ir)
    requires
        ir.wf(),
        cg_pcre2_syntax::subset::ir_is_rseq(ir),
    ensures
        forall|k: int| 0 <= k < ir.nodes@.len() ==> {
            let kind = #[trigger] ir.nodes@[k].kind;
            kind is Literal || kind is CaselessLiteral || kind is AnyChar || kind is AnyNotNewline || kind is Class || kind is Empty || kind is Concat || (kind matches ir::NodeKind::Repeat(r) && r.max != Some(0u32))
        },
{
    assert forall|k: int| 0 <= k < ir.nodes@.len() implies {
        let kind = #[trigger] ir.nodes@[k].kind;
        kind is Literal || kind is CaselessLiteral || kind is AnyChar || kind is AnyNotNewline || kind is Class || kind is Empty || kind is Concat || (kind matches ir::NodeKind::Repeat(r) && r.max != Some(0u32))
    } by {
        let r = ir.root.spec_index() as int;
        if k < r {
            assert(cg_pcre2_syntax::subset::ir_sitem(&ir.nodes@[k]) || cg_pcre2_syntax::subset::ir_rep_at(ir, k));
        } else if !(ir.nodes@[r].kind is Concat) && !(ir.nodes@[r].kind is Empty) {
            assert(cg_pcre2_syntax::subset::ir_piece_at(ir, r));
        }
    }
}

/// The nodes of a pattern of alternatives and groups' IR: items, repeats
/// by `*`, `+` or `?`, `Concat`s, `Alternation`s and groups, and `^` and
/// `$` outside `MULTILINE`; no verb, callout, lookaround or other
/// assertion.
spec fn gkinds(ir: &Ir) -> bool {
    forall|k: int| 0 <= k < ir.nodes@.len() ==> {
        let kind = #[trigger] ir.nodes@[k].kind;
        kind is Literal || kind is CaselessLiteral || kind is AnyChar || kind is AnyNotNewline || kind is Class || kind is Concat
            || kind is Alternation || kind is Group || kind is Capture || (kind matches ir::NodeKind::Repeat(r) && r.max != Some(0u32))
            || (kind matches ir::NodeKind::Assertion(a) && (a is Circ || a is Dollar))
    }
}

/// A pattern of alternatives and groups' IR has the nodes [`gkinds`]
/// says.
proof fn lemma_gnodes(ir: &Ir)
    requires
        cg_pcre2_syntax::subset::ir_is_cgseq(ir),
    ensures
        gkinds(ir),
{
    cg_pcre2_syntax::subset::lemma_cgseq_inodes(ir);
    assert forall|k: int| 0 <= k < ir.nodes@.len() implies {
        let kind = #[trigger] ir.nodes@[k].kind;
        kind is Literal || kind is CaselessLiteral || kind is AnyChar || kind is AnyNotNewline || kind is Class || kind is Concat
            || kind is Alternation || kind is Group || kind is Capture || (kind matches ir::NodeKind::Repeat(r) && r.max != Some(0u32))
            || (kind matches ir::NodeKind::Assertion(a) && (a is Circ || a is Dollar))
    } by {
        assert(cg_pcre2_syntax::subset::cignode(ir.nodes@, k));
    }
}

/// The [`Info`] facts that come straight from the IR; the study fills the
/// rest (#29).
fn basic_info(ir: &Ir, options: &CompileOptions, width: Width) -> (r: Result<Info, CompileError>)
    ensures
        r matches Ok(info) ==> info.capture_count == ir.captures && info.all_options
            == ir.options.compile && info.arg_options == options.options,
        r matches Ok(info) ==> (run_ir(ir, options) ==> info == run_info(options)),
        r matches Ok(info) ==> (grun_ir(ir, options) ==> info == grun_info(options, ir.captures)),
{
    proof {
        if run_ir(ir, options) {
            lemma_run_nodes(ir);
        }
        if grun_ir(ir, options) {
            lemma_gnodes(ir);
        }
    }
    let name_count = match u32::try_from(ir.names.len()) {
        Ok(n) => n,
        Err(_) => return Err(compile::internal()),
    };
    let name_entry_size = match u32::try_from(ir.names.entry_size(width)) {
        Ok(n) => n,
        Err(_) => return Err(compile::internal()),
    };
    Ok(
        Info {
            all_options: ir.options.compile,
            arg_options: options.options,
            extra_options: ir.options.extra | options.extra_options & CG_PCRE2_EXTRA_NO_LINEAR,
            backref_max: ir.facts.max_backref,
            bsr: ir.bsr,
            capture_count: ir.captures,
            has_cr_or_lf: ir.facts.has_cr_or_lf,
            match_limit: ir.limits.match_limit,
            depth_limit: ir.limits.depth,
            heap_limit: ir.limits.heap,
            name_count,
            name_entry_size,
            newline: ir.newline,
            has_backslash_c: ir.facts.has_code_unit,
            no_jit: ir.facts.no_jit,
            max_lookbehind: max_lookbehind(ir),
            ..Info::default()
        },
    )
}

/// Node `k` of `ir` is a `\b` or `\B`, UCP or not.
pub(crate) open spec fn word_boundary_at(ir: &Ir, k: int) -> bool {
    ir.nodes@[k].kind matches ir::NodeKind::Assertion(ir::Anchor::WordBoundary { .. })
}

/// `PCRE2_INFO_MAXLOOKBEHIND`, as `pcre2_compile.c` computes it: the
/// longest branch of any lookbehind the lookbehind pass measured
/// (`set_lookbehind_lengths()`), and at least 1 when the pattern has `\b`,
/// `\B` or `\A` anywhere (`compile_branch()`). A nested lookbehind adds
/// nothing to its enclosing one, as upstream.
///
/// A `\b` makes it at least 1, so the floor of the first fragment is
/// below a start offset whose unit before it is ASCII (UB1,
/// `driver::lemma_floor_before_start`).
// Nested `if`s, not a let chain or a match guard over two bindings.
#[allow(clippy::collapsible_if)]
fn max_lookbehind(ir: &Ir) -> (r: u32)
    ensures
        (forall|k: int| 0 <= k < ir.nodes@.len() ==> !(#[trigger] ir.nodes@[k].kind is Lookaround)
            && !(ir.nodes@[k].kind matches ir::NodeKind::Assertion(a) && !(a is Circ || a is Dollar))) ==> r == 0,
        (exists|k: int| 0 <= k < ir.nodes@.len() && #[trigger] word_boundary_at(ir, k)) ==> r >= 1,
{
    let mut max = 0;
    let mut looks_back = false;
    let mut i = 0;
    while i < ir.nodes.len()
        invariant
            i <= ir.nodes@.len(),
            (forall|k: int| 0 <= k < ir.nodes@.len() ==> !(#[trigger] ir.nodes@[k].kind is Lookaround)
                && !(ir.nodes@[k].kind matches ir::NodeKind::Assertion(a) && !(a is Circ || a is Dollar))) ==> max == 0 && !looks_back,
            (exists|k: int| 0 <= k < i && #[trigger] word_boundary_at(ir, k)) ==> looks_back,
        decreases ir.nodes@.len() - i,
    {
        match &ir.nodes[i].kind {
            ir::NodeKind::Lookaround(l) => {
                if l.direction == ir::LookDirection::Behind {
                    if let Some(len) = l.length {
                        if len.max > max {
                            max = len.max;
                        }
                    }
                }
            },
            ir::NodeKind::Assertion(ir::Anchor::WordBoundary { .. })
            | ir::NodeKind::Assertion(ir::Anchor::SubjectStart) => looks_back = true,
            _ => {},
        }
        i += 1;
    }
    if max == 0 && looks_back {
        1
    } else {
        max
    }
}

/// `v` as a unit of `U`; a value the width cannot hold is a compiler bug.
fn unit<U: CodeUnit>(v: u32) -> (r: Result<U, CompileError>)
    ensures
        r matches Ok(u) ==> u.spec_value() == v,
        r is Err <==> v > U::MAX,
{
    match U::from_value(v) {
        Some(u) => Ok(u),
        None => Err(compile::internal()),
    }
}

/// Appends `v` as a unit of `U` ([`unit`]) after its own reservation.
fn push_unit<U: CodeUnit>(table: &mut Vec<U>, v: u32) -> (r: Result<(), CompileError>) {
    let u = unit(v)?;
    if crate::budget::reserve_one(table).is_err() {
        return Err(heap_failed());
    }
    crate::budget::push_within(table, u);
    Ok(())
}

/// The name table in upstream's layout for `U`'s library
/// (`PCRE2_INFO_NAMETABLE`, `add_name_to_table()`): the group number as
/// `PUT2` stores it (two big-endian bytes in the 8-bit library, one unit
/// in the 16- and 32-bit ones), the name, then NULs to the entry size.
// `len() == 0`, not `is_empty()`, which has no specification.
#[allow(clippy::len_zero)]
fn name_table<U: CodeUnit>(ir: &Ir) -> (r: Result<Box<[U]>, CompileError>)
    ensures
        ir.names.spec_entries().len() == 0 ==> (r matches Ok(t) ==> t@.len() == 0),
{
    if ir.names.len() == 0 {
        return Ok(boxed(Vec::new()));
    }
    let size = ir.names.entry_size(U::WIDTH);
    let total = match size.checked_mul(ir.names.len()) {
        Some(t) => t,
        None => return Err(compile::internal()),
    };
    let zero = unit::<U>(0)?;
    let mut table = Vec::new();
    if vec_try_reserve_exact(&mut table, total).is_err() {
        return Err(heap_failed());
    }
    let entries = ir.names.entries();
    let mut k = 0;
    while k < entries.len()
        decreases entries@.len() - k,
    {
        let entry = &entries[k];
        let group = match u16::try_from(entry.group) {
            Ok(g) => g,
            Err(_) => return Err(compile::internal()),
        };
        let start = table.len();
        // `total` is reserved up front, which the proof does not tie to
        // the entries, so each growth follows its own reservation; with
        // the room already there, each is only a capacity check.
        if U::WIDTH == Width::W8 {
            push_unit(&mut table, (group / 256) as u32)?;
            push_unit(&mut table, (group % 256) as u32)?;
        } else {
            push_unit(&mut table, group as u32)?;
        }
        // Names are widened code units (design 4.9), which fit the
        // pattern's width.
        let mut j = 0;
        while j < entry.name.len()
            decreases entry.name@.len() - j,
        {
            push_unit(&mut table, entry.name[j])?;
            j += 1;
        }
        let end = match start.checked_add(size) {
            Some(e) => e,
            None => return Err(compile::internal()),
        };
        if table.len() >= end {
            // The entry size leaves room for the longest name and a NUL.
            return Err(compile::internal());
        }
        let pad = end - table.len();
        if crate::budget::try_reserve(&mut table, pad).is_err() {
            return Err(heap_failed());
        }
        crate::budget::resize_within(&mut table, end, zero);
        k += 1;
    }
    match crate::budget::try_boxed(table) {
        Some(b) => Ok(b),
        None => Err(heap_failed()),
    }
}

/// `v` with the units of `s` appended, into room the caller reserved
/// (`budget::extend_within`, S-vm13, whose `ensures` is equality where
/// vstd's `extend_from_slice` gives clones; verus/theorems/HL5.md).
pub(crate) fn push_units<U: CodeUnit>(v: &mut Vec<U>, s: &[U])
    requires
        old(v)@.len() + s@.len() <= crate::budget::spec_capacity(old(v)),
    ensures
        final(v)@ == old(v)@ + s@,
        crate::budget::spec_capacity(final(v)) == crate::budget::spec_capacity(old(v)),
{
    crate::budget::extend_within(v, s);
}

/// The mark table and where each name starts in it.
type MarkTable<U> = (Box<[U]>, Box<[usize]>);

/// The mark table: each verb name as a length unit, the name and a NUL
/// (the parser bounds names by upstream's `MAX_MARK`, 255 units in the
/// 8-bit library and 65535 in the others, so the length fits a unit), and
/// where each name starts: one offset per name, each just after the
/// name's length unit, which holds the name's length.
fn mark_table<U: CodeUnit>(prog: &vm::Program<U>) -> (r: Result<MarkTable<U>, CompileError>)
    ensures
        r matches Ok((marks, offsets)) ==> {
            &&& offsets@.len() == prog.verb_names@.len()
            &&& forall|j: int|
                0 <= j < offsets@.len() ==> {
                    &&& 1 <= #[trigger] offsets@[j] <= marks@.len()
                    &&& marks@[offsets@[j] - 1].spec_value() == prog.verb_names@[j]@.len()
                    &&& offsets@[j] + prog.verb_names@[j]@.len() < marks@.len()
                    &&& marks@.subrange(
                        offsets@[j] as int,
                        offsets@[j] + prog.verb_names@[j]@.len(),
                    ) == prog.verb_names@[j]@
                }
        },
{
    let zero = unit::<U>(0)?;
    let mut marks: Vec<U> = Vec::new();
    let mut offsets: Vec<usize> = Vec::new();
    if vec_try_reserve_exact(&mut offsets, prog.verb_names.len()).is_err() {
        return Err(heap_failed());
    }
    let mut k = 0;
    while k < prog.verb_names.len()
        invariant
            offsets@.len() == k,
            k <= prog.verb_names@.len(),
            crate::budget::spec_capacity(&offsets) >= prog.verb_names@.len(),
            zero.spec_value() == 0,
            forall|j: int|
                0 <= j < k ==> {
                    &&& 1 <= #[trigger] offsets@[j] <= marks@.len()
                    &&& marks@[offsets@[j] - 1].spec_value() == prog.verb_names@[j]@.len()
                    &&& offsets@[j] + prog.verb_names@[j]@.len() < marks@.len()
                    &&& marks@.subrange(
                        offsets@[j] as int,
                        offsets@[j] + prog.verb_names@[j]@.len(),
                    ) == prog.verb_names@[j]@
                },
        decreases prog.verb_names@.len() - k,
    {
        let name = &prog.verb_names[k];
        let len = match u32::try_from(name.len()) {
            Ok(l) => l,
            Err(_) => return Err(compile::internal()),
        };
        // No name holds `usize::MAX - 1` units, so `None` is not reached; a
        // reservation that large would fail the same way.
        let room = match name.len().checked_add(2) {
            Some(n) => n,
            None => return Err(heap_failed()),
        };
        if crate::budget::try_reserve(&mut marks, room).is_err() {
            return Err(heap_failed());
        }
        let len_unit = unit(len)?;
        let ghost before = marks@;
        crate::budget::push_within(&mut marks, len_unit);
        let at = marks.len();
        crate::budget::push_within(&mut offsets, at);
        push_units(&mut marks, name.as_slice());
        crate::budget::push_within(&mut marks, zero);
        proof {
            assert forall|j: int| 0 <= j < k + 1 implies {
                &&& 1 <= #[trigger] offsets@[j] <= marks@.len()
                &&& marks@[offsets@[j] - 1].spec_value() == prog.verb_names@[j]@.len()
                &&& offsets@[j] + prog.verb_names@[j]@.len() < marks@.len()
                &&& marks@.subrange(
                    offsets@[j] as int,
                    offsets@[j] + prog.verb_names@[j]@.len(),
                ) == prog.verb_names@[j]@
            } by {
                if j < k {
                    assert(marks@.subrange(0, before.len() as int) == before);
                    assert(marks@.subrange(
                        offsets@[j] as int,
                        offsets@[j] + prog.verb_names@[j]@.len(),
                    ) == before.subrange(
                        offsets@[j] as int,
                        offsets@[j] + prog.verb_names@[j]@.len(),
                    ));
                } else {
                    assert(marks@.subrange(
                        offsets@[j] as int,
                        offsets@[j] + prog.verb_names@[j]@.len(),
                    ) =~= name@);
                }
            }
        }
        k += 1;
    }
    let Some(marks) = crate::budget::try_boxed(marks) else {
        return Err(heap_failed());
    };
    let Some(offsets) = crate::budget::try_boxed(offsets) else {
        return Err(heap_failed());
    };
    Ok((marks, offsets))
}

/// The mark table offset of the verb name a match ended with:
/// `PCRE2_ERROR_INTERNAL` for an index outside the table (which the
/// driver never reports).
fn mark_offset(offsets: &[usize], mark: Option<u32>) -> (r: Result<Option<usize>, MatchError>)
    ensures
        r matches Err(e) ==> e.code == codes::ERROR_INTERNAL,
        mark is None ==> r == Ok::<Option<usize>, MatchError>(None),
        r matches Ok(Some(o)) ==> mark matches Some(i) && i < offsets@.len() && o
            == offsets@[i as int],
{
    let internal = MatchError { code: codes::ERROR_INTERNAL, offset: 0 };
    match mark {
        Some(i) => {
            let i = match usize::try_from(i) {
                Ok(i) => i,
                Err(_) => return Err(internal),
            };
            match offsets.get(i) {
                Some(o) => Ok(Some(*o)),
                None => Err(internal),
            }
        },
        None => Ok(None),
    }
}

impl<U: CodeUnit> Program<U> {
    /// The pattern's literal facts: [`Info::literals`], or for a pattern
    /// that left them to its prefilter's build, made from the linear
    /// program's IR ([`deferred_literals`]).
    pub(crate) fn literals(&self, info: &Info) -> Literals {
        match (self.defer_lit, self.linear()) {
            (true, Some(l)) => deferred_literals(l),
            _ => info.literals.clone(),
        }
    }
}

/// The literal facts of a pattern that left them to its prefilter's build
/// (`compile`), made from the IR its linear program keeps.
fn deferred_literals(l: &Linear) -> Literals {
    literals::analyze_on(l.ir(), literals::WORK_LIMIT).literals
}

} // verus!

// vstd's `RwLock` keeps its value in a `PCell`, which never drops it: a
// fast-tier pattern dropped before its tier-up took the front would leak
// it.
#[cfg(test)]
std::thread_local! {
    static REFUSE_TIER_UP: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Whether this thread's tests make the tier-up's compile fail
/// ([`refuse_tier_up`]).
#[cfg(test)]
fn tier_up_refused() -> bool {
    REFUSE_TIER_UP.with(std::cell::Cell::get)
}

/// Makes [`tier_up`]'s compile fail with `PCRE2_ERROR_HEAP_FAILED` (or
/// succeed again) on this thread, as an allocator out of memory would.
#[cfg(test)]
pub(crate) fn refuse_tier_up(on: bool) {
    REFUSE_TIER_UP.with(|r| r.set(on));
}

#[cfg(test)]
std::thread_local! {
    static KEPT_COPIES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts, on this thread, a tier-up that keeps the copied program
/// ([`kept_copies`]).
#[cfg(test)]
fn note_kept_copy() {
    KEPT_COPIES.with(|n| n.set(n.get() + 1));
}

/// How many tier-ups on this thread have kept the copied program, rather
/// than compiling it again ([`finish_kept`]).
#[cfg(test)]
pub(crate) fn kept_copies() -> usize {
    KEPT_COPIES.with(std::cell::Cell::get)
}

#[cfg(test)]
std::thread_local! {
    static MASKS_SET: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts, on this thread, a tier-up front that set a direct emit's mask
/// ([`masks_set`]).
#[cfg(test)]
fn note_mask_set() {
    MASKS_SET.with(|n| n.set(n.get() + 1));
}

/// How many tier-up fronts on this thread have set a direct emit's mask
/// on the IR, rather than deciding the repeats again ([`front_kept`]).
#[cfg(test)]
pub(crate) fn masks_set() -> usize {
    MASKS_SET.with(std::cell::Cell::get)
}

#[cfg(test)]
std::thread_local! {
    static VERIFICATIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Counts, on this thread, a compiled program [`finish_tail`] verifies
/// ([`verifications`]).
#[cfg(test)]
fn note_verification() {
    VERIFICATIONS.with(|n| n.set(n.get() + 1));
}

/// How many compiled programs [`finish_tail`] has verified on this thread.
#[cfg(test)]
pub(crate) fn verifications() -> usize {
    VERIFICATIONS.with(std::cell::Cell::get)
}

#[cfg(test)]
impl Scratch {
    /// Bytes the VM's memo table holds (for tests).
    pub(crate) fn memo_bytes(&self) -> usize {
        self.state
            .as_ref()
            .map(|b| &b[0])
            .map_or(0, |s| s.memo.bytes())
    }
}

/// The compile result, which `tests/compile_core.rs` fingerprints: the
/// prefilter fields follow from the program and [`Info::literals`], and
/// the prefilter is built on first use, so they are left out.
impl<U: CodeUnit> core::fmt::Debug for Program<U> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Program")
            .field("vm", &self.vm)
            .field("facts", &self.facts)
            .field("mark_offsets", &self.mark_offsets)
            .field("callout_strings", &self.callout_strings)
            .field("linear", &self.linear)
            .finish()
    }
}

verus! {

impl<U: CodeUnit> Program<U> {
    /// The prefilter, if the pattern may have one and its literal facts
    /// ([`Program::literals`]) give one.
    #[allow(clippy::manual_map)] // Verus takes `match`, not a closure.
    pub(crate) fn prefilter(&self, info: &Info) -> Option<&Prefilter> {
        if !self.prefilter_ok {
            return None;
        }
        let cell = crate::lazy::get_or_init(
            &self.prefilter,
            || match Prefilter::new(&self.literals(info), &self.facts) {
                Some(p) => Some(Box::new(p)),
                None => None,
            },
        );
        match cell {
            Some(p) => Some(&**p),
            None => None,
        }
    }
}

} // verus!

impl<U: CodeUnit> Program<U> {
    /// The prefilter cell: `None` until a call asks for the prefilter
    /// ([`Program::prefilter`]), then what it built.
    #[cfg(test)]
    pub(crate) fn prefilter_cell(&self) -> Option<&Option<Box<Prefilter>>> {
        self.prefilter.get()
    }
}

impl Scratch {
    /// Whether a call has made the VM's working memory.
    #[cfg(test)]
    pub(crate) fn has_vm_state(&self) -> bool {
        self.state.is_some()
    }

    /// The steps the last linear match charged (design 7).
    #[cfg(test)]
    pub(crate) fn linear_steps(&self) -> u64 {
        self.linear.steps()
    }
}

/// Runs one match. The arguments have passed [`Regex::match_at`]'s checks
/// (option bits, `start <= subject.len()`, partial with end-anchoring,
/// offset limit). The dispatch is [`exec_in`].
/// This form is the tests'; [`Regex::match_with_callout`] calls `exec_in`.
#[cfg(test)]
pub(crate) fn exec<U: CodeUnit>(
    re: &Regex<U>,
    subject: &[U],
    start: usize,
    options: &crate::options::MatchOptions,
    scratch: &mut Scratch,
    ovector: &mut [usize],
    callout: Option<&mut dyn vm::CalloutHandler<U>>,
) -> Result<MatchOutcome, MatchError> {
    if start > subject.len() {
        return Err(MatchError {
            code: codes::ERROR_BADOFFSET,
            offset: 0,
        });
    }
    exec_in(
        re,
        subject,
        start,
        options,
        scratch,
        ovector,
        CalloutRef::new(callout),
    )
}

verus! {

/// A match's callout handler, if any.
#[verifier::reject_recursive_types(U)]
pub(crate) struct CalloutRef<'h, U>(pub(crate) Option<&'h mut dyn vm::CalloutHandler<U>>);

impl<'h, U> CalloutRef<'h, U> {
    /// Wraps the caller's handler.
    pub(crate) fn new(handler: Option<&'h mut dyn vm::CalloutHandler<U>>) -> (r: Self)
        ensures
            r.0 == handler,
    {
        CalloutRef(handler)
    }
}

/// Hands a callout handler the mark as an index into the mark table (what
/// [`MatchOutcome::mark`] holds) instead of the VM's verb name index.
#[verifier::reject_recursive_types(U)]
struct MarkOffsets<'h, U> {
    inner: &'h mut dyn vm::CalloutHandler<U>,
    offsets: &'h [usize],
}

impl<U: Copy> vm::CalloutHandler<U> for MarkOffsets<'_, U> {
    fn callout(&mut self, block: &vm::CalloutBlock<'_, U>) -> i32 {
        let mut block = *block;
        if let Some(i) = block.mark {
            match self.offsets.get(i) {
                Some(offset) => block.mark = Some(*offset),
                None => return codes::ERROR_INTERNAL,
            }
        }
        self.inner.callout(&block)
    }
}

/// The mark table's handler as the VM's.
#[inline(always)]
fn mark_hook<'a, 'h: 'a, U: CodeUnit>(marks: &'a mut Option<MarkOffsets<'h, U>>) -> (r: Option<
    &'a mut dyn vm::CalloutHandler<U>,
>)
    ensures
        r is Some <==> *old(marks) is Some,
{
    match marks {
        Some(m) => {
            let h: &'a mut dyn vm::CalloutHandler<U> = m;
            Some(h)
        },
        None => None,
    }
}

/// A call the one-pass entry did not take asks for it
/// ([`Linear::ask_entry`]), with whether the gate rules it out, as
/// [`exec_native`] asks the gate. Out of line and cold: only the calls
/// before the entry is decided make it.
#[cold]
#[inline(never)]
pub(crate) fn ask_entry<U: CodeUnit>(
    re: &Regex<U>,
    lin: &Linear,
    subject: &[U],
    start: usize,
    options: &crate::options::MatchOptions,
) {
    let program = re.program();
    proof {
        use_type_invariant(program);
    }
    // An ask can build the automaton (`Linear::build_entry`): a call whose
    // heap limit the lowering does not fit makes none (#2070).
    if !lin.lower_fits(options, &program.facts) {
        return;
    }
    let rejected = start <= subject.len() && if program.gate.anchored {
        program.gate.rejects_lead(subject, start, options)
    } else {
        program.gate.rejects(subject, start, options)
    };
    lin.ask_entry_now(rejected, program.gate.anchored);
}

/// [`Regex::native_ready_at`]: the pattern's native-ready word and
/// whether the gate rules the call out ([`gate_rejects`]), once the
/// window after `pcre2_jit_compile` has decided the entry or opened it with
/// no code (`Linear::gate_decided`: until then its asks count the calls the
/// gate rules out, `Linear::ask_entry`). Once a call has
/// found the entry decided ([`Program::gate_first`]), the gate comes
/// first, and a call it rules out does not read the word, whose line,
/// with the linear program, is the one such a call would miss (PHP's
/// router, #1261); the word it gives then is `NO_MAPPER`'s, which the
/// caller does not read.
#[inline(always)]
pub(crate) fn native_ready_at<U: CodeUnit>(
    program: &Program<U>,
    subject: &[U],
    start: usize,
    options: &crate::options::MatchOptions,
) -> (u64, bool)
    requires
        start <= subject@.len(),
{
    let open = options.limits.offset_limit == crate::options::UNSET;
    if open && program.gate_first.load(Ordering::Relaxed) && gate_rejects(program, subject, start, options) {
        return (crate::linear::NO_MAPPER, true);
    }
    match program.linear() {
        Some(l) => {
            let word = l.ready();
            let decided = word & crate::linear::NO_MAPPER == 0 && l.gate_decided();
            if decided && !program.gate_first.load(Ordering::Relaxed) {
                program.gate_first.store(true, Ordering::Relaxed);
                return (word, open && gate_rejects(program, subject, start, options));
            }
            (word, false)
        },
        None => (crate::linear::NO_MAPPER, false),
    }
}

/// [`Regex::quick_gate`]: whether the program's entry is decided
/// ([`Program::gate_first`]), or the program has no linear program and so
/// no entry to decide, and then the compact copy of its gate's reject test
/// ([`driver::QuickGate::of`]), if it has one.
pub(crate) fn quick_gate<U: CodeUnit>(program: &Program<U>) -> (r: (bool, Option<driver::QuickGate>))
    ensures
        r.1 matches Some(q) ==> quick_for(*program, q),
{
    proof {
        use_type_invariant(program);
    }
    // A program with no linear program has no ask to skip: no window
    // decides its entry, and `gate_first` is never set.
    if program.linear().is_none() {
        return (true, driver::QuickGate::of(&program.gate));
    }
    if !program.gate_first.load(Ordering::Relaxed) {
        return (false, None);
    }
    (true, driver::QuickGate::of(&program.gate))
}

/// [`Regex::quick_gate`] before `pcre2_jit_compile`: the compact copy of
/// the program's gate's reject test, if it has one. The matcher tests
/// the gate first, so a call the copy rules out is one it rules out too.
pub(crate) fn quick_gate_copy<U: CodeUnit>(program: &Program<U>) -> (r: Option<driver::QuickGate>)
    ensures
        r matches Some(q) ==> quick_for(*program, q),
{
    proof {
        use_type_invariant(program);
    }
    driver::QuickGate::of(&program.gate)
}

/// `q` is a copy of `program`'s gate's reject test
/// ([`driver::QuickGate::copies`]): a call it rules out
/// (`driver::quick_rules_out`) is one the gate rules out, which the type
/// invariant holds sound for the program (verus/theorems/SO1.md).
pub(crate) closed spec fn quick_for<U: CodeUnit>(program: Program<U>, q: driver::QuickGate) -> bool {
    q.copies(program.gate)
}

/// Whether the gate rules out a call the native entry or the fast route
/// would take ([`exec_native`], [`fast_native`]): the C API asks it before
/// either ([`Regex::native_ready_at`]), so a call it rules out pays for
/// neither (PHP's router's, and its validators' that start with a unit no
/// match starts with or lack the required unit). The whole gate, also for
/// an anchored pattern, whose native code would fail the call at its first
/// units: the routes' own checks cost more than the gate's. Then the
/// required unit, as the routes check it ([`linear_required_rejects`]),
/// which they then leave out.
#[inline(always)]
pub(crate) fn gate_rejects<U: CodeUnit>(
    program: &Program<U>,
    subject: &[U],
    start: usize,
    options: &crate::options::MatchOptions,
) -> bool
    requires
        start <= subject@.len(),
{
    proof {
        use_type_invariant(program);
    }
    program.gate.rejects(subject, start, options) || linear_required_rejects(program, subject, start, options)
}

/// [`required_rejects`] for a call before a native route, on the linear
/// engine's own unit, which `Linear::prove_required` confirmed over the
/// program, as the routes check it ([`linear::required_lacks`]); it
/// profiles the check as [`exec_in`] does.
#[inline(always)]
fn linear_required_rejects<U: CodeUnit>(
    program: &Program<U>,
    subject: &[U],
    start: usize,
    options: &crate::options::MatchOptions,
) -> bool
    requires
        start <= subject@.len(),
{
    let req = program.req_profile.load(Ordering::Relaxed);
    if req & (REQ_DECIDED | REQ_ON) == REQ_DECIDED {
        return false;
    }
    let lin = match program.linear() {
        Some(l) => l,
        None => return false,
    };
    let bytes = match driver::as_bytes(subject) {
        Some(b) => b,
        None => return false,
    };
    match linear::required_lacks(lin, &program.facts, bytes, start, options) {
        Some(lacks) => {
            if req & REQ_DECIDED == 0 {
                note_required(&program.req_profile, lacks);
            }
            lacks
        },
        None => false,
    }
}

/// The program's [`Program::fast`] (`Regex::lean_facts`).
pub(crate) fn fast_facts_of<U: CodeUnit>(program: &Program<U>) -> crate::linear::FastFacts {
    program.fast
}

/// [`exec_native`] for a call the fast route takes
/// (`NativeWord::fast`, [`linear::fast_find`]) that the gate did not rule
/// out ([`gate_rejects`], which the caller asks). `None` sends the call to
/// [`exec_native`]'s path, which answers it.
// (`match` for `?`: the verified code is written in the forms Verus specifies.)
#[allow(clippy::question_mark, clippy::single_match)]
#[inline(always)]
pub(crate) fn fast_native<U: CodeUnit>(
    re: &Regex<U>,
    subject: &[U],
    start: usize,
    options: &crate::options::MatchOptions,
    ovector: &mut [usize],
) -> (r: Option<crate::regex::FastOut>)
    requires
        start <= subject@.len(),
    ensures
        r matches Some(fo) ==> fo.start <= subject@.len(),
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
{
    let (program, info) = re.active();
    proof {
        use_type_invariant(program);
    }
    // The caller asked the gate ([`gate_rejects`]).
    let lin = match program.linear() {
        Some(l) => l,
        None => return None,
    };
    let bytes = match driver::as_bytes(subject) {
        Some(b) => b,
        None => return None,
    };
    let prefilter = linear_prefilter(program, info);
    // A pattern whose program decided a lean route's facts.
    if program.fast.dense {
        match linear::lean_dense(lin, &program.facts, program.fast, bytes, start, options, ovector) {
            Some(fo) => {
                linear::note_lean(true);
                return Some(fo);
            },
            None => {},
        }
    } else if program.fast.find {
        match linear::lean_find(lin, &program.facts, program.fast, bytes, start, options, ovector) {
            Some(fo) => {
                linear::note_lean(false);
                return Some(fo);
            },
            None => {},
        }
    }
    // The caller asked the required unit too ([`gate_rejects`]).
    let check_required = false;
    linear::fast_find(lin, &program.facts, &prefilter, bytes, start, options, ovector, check_required)
}

/// A call the pattern's native code answers alone (`pcre2_jit_match`,
/// [`linear::exec_native`]): the outcome, or `None` when [`exec_in`] must
/// run the call. When it answers, it answers as [`exec_in`]'s linear path.
/// The caller asks the gate first ([`gate_rejects`]): it only rules out
/// calls with no match, which the search finds too.
// (`match` for `?`: the verified code is written in the forms Verus specifies.)
#[allow(clippy::question_mark)]
#[inline(always)]
pub(crate) fn exec_native<U: CodeUnit>(
    re: &Regex<U>,
    subject: &[U],
    start: usize,
    options: &crate::options::MatchOptions,
    ovector: &mut [usize],
) -> (r: Option<Result<MatchOutcome, MatchError>>)
    requires
        start <= subject@.len(),
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
{
    let program = re.program();
    proof {
        use_type_invariant(program);
    }
    // The caller asked the gate ([`gate_rejects`]).
    let lin = match program.linear() {
        Some(l) => l,
        None => return None,
    };
    let bytes = match driver::as_bytes(subject) {
        Some(b) => b,
        None => return None,
    };
    // The caller asked the required unit too ([`gate_rejects`]), and
    // profiles it as `exec_in` does.
    let check_required = false;
    match linear::exec_native(lin, &program.facts, bytes, start, options, ovector, check_required) {
        Ok(Some(outcome)) => Some(Ok(outcome)),
        Ok(None) => None,
        Err(e) => Some(Err(e)),
    }
}

/// The calls of [`exec_in`] that profile the required code unit's check
/// ([`Program::req_profile`]) before it is decided.
pub(crate) const REQ_PROFILE_CALLS: u32 = 64;

/// How many of the profiled calls must lack the unit for the check to
/// stay: 6 of 64, about 9%. The check costs a call whose subject has the
/// unit a scan to its first occurrence, and saves one that lacks it the
/// engine; the two even out at about 7% lacking (bench.php's validate and
/// markdown rows).
const REQ_PROFILE_ABSENT: u32 = 6;

/// The profile counts the calls below this bit, and from it the calls
/// that lacked the unit.
const REQ_ABSENT_ONE: u32 = 0x1000;

/// The profile is over and the decision made.
pub(crate) const REQ_DECIDED: u32 = 0x4000_0000;

/// The decision: the check stays.
pub(crate) const REQ_ON: u32 = 0x8000_0000;

/// Counts a profiled call in `profile` ([`Program::req_profile`]), which
/// lacked the required unit if `lacks`; the call that completes the
/// profile decides ([`required_check`]). Calls that race it may count past
/// the profile's end before they see the decision, which the decision
/// overwrites; its counts need not be exact, as it only picks a path.
#[inline(never)]
fn note_required(profile: &AtomicU32, lacks: bool) {
    let one = if lacks {
        REQ_ABSENT_ONE + 1
    } else {
        1
    };
    let old = profile.fetch_add(one, Ordering::Relaxed);
    if old % REQ_ABSENT_ONE == REQ_PROFILE_CALLS - 1 {
        let absent = (old / REQ_ABSENT_ONE) % REQ_ABSENT_ONE + if lacks {
            1
        } else {
            0
        };
        profile.store(
            if required_check(absent) {
                REQ_DECIDED | REQ_ON
            } else {
                REQ_DECIDED
            },
            Ordering::Relaxed,
        );
    }
}

/// Whether the required code unit rules out a call (design 9): a subject
/// without it is no match, as the search's first start-of-match check
/// finds before any attempt (`driver::Gate::check_required`). The calls of
/// the profile check it and count, and the calls after it check it if the
/// profile kept it. [`exec_in`] asks it after the gate.
#[inline(always)]
pub(crate) fn required_rejects<U: CodeUnit>(
    program: &Program<U>,
    subject: &[U],
    start: usize,
    options: &crate::options::MatchOptions,
) -> bool {
    let req = program.req_profile.load(Ordering::Relaxed);
    if req & (REQ_DECIDED | REQ_ON) == REQ_DECIDED {
        return false;
    }
    match program.gate.check_required(subject, start, options) {
        Some(lacks) => {
            if req & REQ_DECIDED == 0 {
                note_required(&program.req_profile, lacks);
            }
            lacks
        },
        None => false,
    }
}

/// The required unit check's rule (design 9): after
/// [`REQ_PROFILE_CALLS`] profiled calls of which `absent` lacked the
/// required code unit, whether the calls after them check it before
/// either engine. It never changes an answer: the check reports
/// what the search would.
fn required_check(absent: u32) -> bool {
    absent >= REQ_PROFILE_ABSENT
}

/// The linear engine's match (`linear::exec`, verified in CS4): `Ok(None)`
/// when the call must go to the VM.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
#[allow(clippy::single_match)] // Verus takes `match`, not `if let`.
fn run_linear<U: CodeUnit>(
    lin: &Linear,
    facts: &PatternFacts,
    prefilter: &LinearPrefilter<'_, U>,
    subject: &[u8],
    start: usize,
    options: &crate::options::MatchOptions,
    cache: &mut linear::Cache,
    ovector: &mut [usize],
) -> (r: Result<Option<MatchOutcome>, MatchError>)
    requires
        start <= subject@.len(),
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
{
    // A capture search of a pattern whose table route is open may take it
    // (`linear::exec_route`), with no search state; a pattern the route is
    // off for pays a load and a branch. An anchored search with an ovector
    // of one pair is a capture search too when a group may be unset
    // (libselinux's, #2538).
    if ovector.len() >= 2 && lin.route_open() {
        match linear::exec_route(lin, facts, subject, start, options, ovector) {
            Some(r) => return r,
            None => {},
        }
    }
    run_linear_search(lin, facts, prefilter, subject, start, options, cache, ovector)
}

/// [`run_linear`]'s search, once the table route has not answered. Its
/// own function, so the route's contract and CAP's narrowed ovector are
/// proved apart.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn run_linear_search<U: CodeUnit>(
    lin: &Linear,
    facts: &PatternFacts,
    prefilter: &LinearPrefilter<'_, U>,
    subject: &[u8],
    start: usize,
    options: &crate::options::MatchOptions,
    cache: &mut linear::Cache,
    ovector: &mut [usize],
) -> (r: Result<Option<MatchOutcome>, MatchError>)
    requires
        start <= subject@.len(),
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
{
    // A search whose groups CAP takes from the span runs as a group-0
    // search on pair 0, and its groups are written after it
    // (`linear::cap_pre`, `linear::cap_fill`). Every other search pays the
    // flag's load and branch.
    let ovector = if lin.cap_on() && linear::cap_pre(lin, prefilter, options, cache, ovector.len(), subject.len() - start) {
        &mut ovector[..2]
    } else {
        ovector
    };
    linear::exec(lin, facts, prefilter, subject, start, options, cache, ovector)
}

/// [`run_linear`] for a pattern whose one-pass table needs
/// `onepass::WIDE` slots (`linear::exec_wide`), which `run_linear`
/// declines. Cold and out of line, so the calls of every other pattern
/// run the code they did.
#[cold]
#[inline(never)]
fn run_linear_wide<U: CodeUnit>(
    re: &Regex<U>,
    subject: &[u8],
    start: usize,
    options: &crate::options::MatchOptions,
    scratch: &mut Scratch,
    ovector: &mut [usize],
) -> (r: Result<Option<MatchOutcome>, MatchError>)
    requires
        start <= subject@.len(),
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
{
    let (program, info) = re.active();
    match program.linear() {
        Some(lin) => linear::exec_wide(
            lin,
            &program.facts,
            &linear_prefilter(program, info),
            subject,
            start,
            options,
            &mut scratch.linear,
            ovector,
        ),
        None => Ok(None),
    }
}

/// The code object's prefilter for the linear engine's start positions
/// (`linear::find`), which fetches it only once a position has failed:
/// most calls never need it. Its matches do not depend on the prefilter,
/// so the VM's test switch (`prefilter::enabled`) does not apply.
#[verifier::reject_recursive_types(U)]
#[allow(missing_debug_implementations)]
pub(crate) struct LinearPrefilter<'a, U: CodeUnit> {
    source: Option<(&'a Program<U>, &'a Info)>,
}

impl<'a, U: CodeUnit> LinearPrefilter<'a, U> {
    /// No prefilter (tests of the linear engine alone).
    #[cfg(test)]
    pub(crate) fn none() -> LinearPrefilter<'a, U> {
        LinearPrefilter { source: None }
    }

    /// The prefilter, built on first use (`Program::prefilter`).
    pub(crate) fn get(&self) -> Option<&'a Prefilter> {
        match self.source {
            Some((program, info)) => program.prefilter(info),
            None => None,
        }
    }
}

impl<'a, U: CodeUnit> LinearPrefilter<'a, U> {
    /// The program the code object's VM runs, if the prefilter has a code
    /// object and it has one.
    pub(crate) closed spec fn spec_vm(&self) -> Option<vm::Program<U>> {
        match self.source {
            Some((program, _)) => program.vm_program(),
            None => None,
        }
    }

    /// The prefilter's code object has a VM program and `linear` as its
    /// linear engine ([`linear_prefilter`] of the code object a search
    /// runs, as [`exec_in`] passes it).
    pub(crate) closed spec fn of_linear(&self, linear: &Linear) -> bool {
        self.source matches Some((program, _)) && program.vm is Some && program.linear_engine() == Some(*linear)
    }
}

/// The linear engine's view of `program`'s prefilter.
pub(crate) fn linear_prefilter<'p, U: CodeUnit>(program: &'p Program<U>, info: &'p Info) -> (r: LinearPrefilter<'p, U>)
    ensures
        program.vm_program() is Some ==> (program.linear_engine() matches Some(l) ==> r.of_linear(&l)),
{
    LinearPrefilter { source: Some((program, info)) }
}

/// S-le1-1's restated contract for the code object a linear search runs
/// (UB1, #1155): where `prefilter` is that code object's
/// ([`LinearPrefilter::of_linear`]), its VM program is `linear`'s
/// ([`Program::vm_seam_linked`], the type invariant), so at every attempt
/// where `linear::seam_at` holds the state model's attempt over it
/// answers as over any `ascii_bs` program (`linear::provenance::seam_holds`).
/// `linear::exec` calls it, so its postcondition states the contract.
/// Proof only: it compiles to nothing.
#[inline(always)]
// `program` is read only by the proof, which a build without Verus drops.
#[allow(unused_variables)]
pub(crate) fn seam_contract<U: CodeUnit>(prefilter: &LinearPrefilter<'_, U>, linear: &Linear)
    ensures
        prefilter.of_linear(linear) ==> crate::linear::provenance::seam_holds(linear, prefilter.spec_vm()->Some_0),
{
    if let Some((program, _)) = prefilter.source {
        proof {
            use_type_invariant(program);
            if prefilter.of_linear(linear) {
                crate::linear::provenance::lemma_linked_holds(linear, program.vm->Some_0.program());
            }
        }
    }
}

/// The code object's prefilter when prefilters are on
/// (`program.prefilter(info).filter(|_| prefilter::enabled())`), over
/// `Program::prefilter`'s contract (S-dr1-3).
#[inline(always)]
fn prefilter_for<'p, U: CodeUnit>(program: &'p Program<U>, info: &'p Info) -> Option<&'p Prefilter> {
    match program.prefilter(info) {
        Some(p) => if prefilter::enabled() {
            Some(p)
        } else {
            None
        },
        None => None,
    }
}

/// The VM's match through the driver (`driver::run_with_prefilter`), with
/// the callout handler seeing marks as mark table offsets
/// ([`MarkOffsets`]). The driver writes the ovector only through its
/// `report`: every pair written is unset or inside the subject (OV1, DR1).
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn run_vm<U: CodeUnit>(
    vm: &VerifiedProgram<U>,
    facts: PatternFacts,
    mark_offsets: &[usize],
    prefilter: Option<&Prefilter>,
    start_opt: &driver::StartOpt<U>,
    quiet: bool,
    window: bool,
    subject: &[U],
    start: usize,
    options: &crate::options::MatchOptions,
    state: &mut vm::MatchState,
    ovector: &mut [usize],
    callout: CalloutRef<'_, U>,
) -> (r: Result<driver::MatchReport, MatchError>)
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
        r matches Err(e) && crate::driver::limit_error(e.code) ==> final(ovector)@ == old(ovector)@,
        r matches Ok(m) ==> (m.status == crate::regex::MatchStatus::Matched && vm::witness::wt_prog(&vm.program())
            && options.options & crate::options::PARTIAL_HARD == 0 ==> exists|e: int|
            #[trigger] vm::witness::matched(&vm.program(), subject@, m.startchar as int, e)),
{
    let pattern = driver::Pattern { program: vm, facts };
    // A callout handler and a program with callout points: the VM calls
    // out at each, and native code, which steps over them as with no
    // callout function (BT-callout-nop, #1831), does not run.
    let calls_out = callout.0.is_some() && !vm.as_program().callouts.is_empty();
    let mut marks = match callout.0 {
        Some(inner) => Some(MarkOffsets { inner, offsets: mark_offsets }),
        None => None,
    };
    // Whether this call's attempts may run the backtracking JIT's native
    // code (`vm::bt`), which only picks a path.
    state.bt.on = !calls_out && vm::bt::bt_ask(vm, options.options, subject, start);
    let r = driver::run_with_prefilter(
        &pattern,
        prefilter,
        start_opt,
        quiet,
        window,
        subject,
        start,
        options,
        state,
        ovector,
        mark_hook(&mut marks),
    );
    state.bt.on = false;
    r
}

/// A partial match of `re` runs on its compile per branch
/// ([`Program::reorders`], [`compile_ordered`]; #2437).
#[inline(always)]
pub(crate) fn reorders<U: CodeUnit>(re: &Regex<U>) -> bool {
    re.active().0.reorders
}

/// The match dispatch: the linear engine when it takes the call (an
/// 8-bit pattern with a linear program, on an 8-bit subject), the VM
/// otherwise; a program-less pattern (tests only) is
/// `PCRE2_ERROR_INTERNAL`, and a match's mark is its mark table offset.
// Nested `if`s, not a let chain, which Verus does not support.
#[allow(clippy::collapsible_if)]
pub(crate) fn exec_in<U: CodeUnit>(
    re: &Regex<U>,
    subject: &[U],
    start: usize,
    options: &crate::options::MatchOptions,
    scratch: &mut Scratch,
    ovector: &mut [usize],
    callout: CalloutRef<'_, U>,
) -> (r: Result<MatchOutcome, MatchError>)
    requires
        start <= subject@.len(),
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
{
    // #2437: a partial match sees the order a lookbehind's branches are
    // tried in through the hitend.
    if options.options & (crate::options::PARTIAL_HARD | crate::options::PARTIAL_SOFT) != 0 && reorders(re) {
        if let Some(c) = ordered_of(re) {
            return exec_ordered(c, subject, start, options, scratch, ovector, callout);
        }
    }
    if let Some(t) = re.tiered().tier() {
        if let Some(r) = tier_step(re, t, subject, start, options, scratch, ovector) {
            return r;
        }
    }
    let (program, info) = re.active();
    // The start-of-match checks can rule out every match before either
    // engine starts, as upstream's do before its first attempt.
    proof {
        use_type_invariant(program);
    }
    if program.gate.rejects(subject, start, options) {
        proof {
            use_type_invariant(program);
            // SO1: no attempt of the VM's program at `start`, or at any
            // later start of an unanchored pattern, can report a match.
            if let Some(v) = &program.vm {
                assert(program.gate.sound_for(v.program()));
                assert(forall|at: int, e: int|
                    start <= at <= subject@.len() && (program.gate.anchored ==> at == start) ==> !#[trigger] vm::witness::matched(
                        &v.program(),
                        subject@,
                        at,
                        e,
                    ));
            }
        }
        return Ok(MatchOutcome {
            status: crate::regex::MatchStatus::NoMatch,
            captures: 0,
            mark: None,
            startchar: 0,
            leftchar: 0,
            rightchar: 0,
        });
    }
    // The required code unit (design 9): a subject without it is no match,
    // as the search's first start-of-match check finds before any attempt
    // (`driver::Gate::check_required`). The calls of the profile check it
    // and count, and the calls after it check it if the profile kept it.
    if required_rejects(program, subject, start, options) {
        return Ok(MatchOutcome {
            status: crate::regex::MatchStatus::NoMatch,
            captures: 0,
            mark: None,
            startchar: 0,
            leftchar: 0,
            rightchar: 0,
        });
    }
    // Only an 8-bit pattern has a linear program (`compile`); the subject
    // view is the second half of that gate (design 4.9 rule 6).
    if let Some(lin) = program.linear() {
        if let Some(bytes) = driver::as_bytes(subject) {
            // A pattern's first calls run on the VM while its automaton
            // waits to be built (TIER, [`wait_on_vm`]). A call the VM does
            // not answer there reaches the linear engine as it would have
            // with no window: its ovector and cache as the call left them
            // (TI1).
            if lin.built_none() {
                if let Waited::Answered(r) = wait_on_vm(re, lin, subject, start, options, scratch, ovector) {
                    return r;
                }
            }
            if let Some(outcome) = linear_answer(re, lin, info, bytes, start, options, scratch, ovector)? {
                return Ok(outcome);
            }
            // Another thread held the pattern's build claim (#1258): the VM
            // answers under the backstop, as a window call does (TI1), and
            // else the linear engine once the build is done, so the answer
            // is the one with no other thread.
            if scratch.linear.take_busy() {
                if let Waited::Answered(r) = backstop_vm(re, lin, subject, start, options, scratch, ovector) {
                    return r;
                }
                scratch.linear.set_block(true);
                let r = linear_answer(re, lin, info, bytes, start, options, scratch, ovector);
                scratch.linear.set_block(false);
                if let Some(outcome) = r? {
                    return Ok(outcome);
                }
            }
        }
    }
    exec_vm(re, subject, start, options, scratch, ovector, callout, false, false)
}

/// The linear engine's answer to a call ([`exec_in`]), or `None` for the
/// VM: the search, then the wide one-pass search for a pattern that needs
/// it. A search that found another thread building the pattern leaves
/// `scratch.linear`'s busy flag set (`linear::Cache::take_busy`).
#[inline(always)]
#[allow(clippy::too_many_arguments)]
// Nested `if`s, not a let chain, which Verus does not support.
#[allow(clippy::collapsible_if)]
fn linear_answer<U: CodeUnit>(
    re: &Regex<U>,
    lin: &Linear,
    info: &Info,
    bytes: &[u8],
    start: usize,
    options: &crate::options::MatchOptions,
    scratch: &mut Scratch,
    ovector: &mut [usize],
) -> (r: Result<Option<MatchOutcome>, MatchError>)
    requires
        start <= bytes@.len(),
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, bytes@.len() as int),
{
    let program = re.program();
    if let Some(outcome) = run_linear(
        lin,
        &program.facts,
        &linear_prefilter(program, info),
        bytes,
        start,
        options,
        &mut scratch.linear,
        ovector,
    )? {
        return Ok(Some(outcome));
    }
    // What answers from here (the wide one-pass search, or the VM)
    // writes every group: nothing for CAP to write.
    scratch.linear.cap_clear();
    // A pattern whose one-pass table needs `onepass::WIDE` slots,
    // which `run_linear` declines (`linear::exec_wide`).
    if lin.wide() {
        if let Some(outcome) = run_linear_wide(re, bytes, start, options, scratch, ovector)? {
            return Ok(Some(outcome));
        }
    }
    Ok(None)
}

/// What a call that may wait on the VM did ([`wait_on_vm`]).
enum Waited {
    /// The VM answered it under the backstop's limit; never with a limit
    /// error (TI1).
    Answered(Result<MatchOutcome, MatchError>),
    /// The linear engine is to answer it: the window has passed, or the
    /// VM reached a limit.
    Linear,
}

/// The longest rest of a subject (from the start offset, in units) that a
/// TIER window call runs on the VM ([`wait_on_vm`]); a longer one goes to
/// the linear engine, which builds the automaton for it. The window's
/// match limit counts match calls, and one match call may read the whole
/// rest (a repeat's run), so the limit bounds a call's work only together
/// with this length.
pub(crate) const WAIT_REST: usize = 256;

/// A call on a pattern whose automaton is not built (TIER): while the
/// pattern is in its window ([`Linear::waits`]) the VM answers, under a
/// match limit at the linear engine's worst case on this subject
/// ([`Linear::wait_limit`]), below the caller's, which counts the match
/// calls of the whole call rather than of each attempt (the driver's
/// `window`). Only a call whose rest of the subject is at most
/// [`WAIT_REST`] units waits, so a window call makes at most
/// `wait_limit(WAIT_REST)` match calls in all, each reading at most
/// [`WAIT_REST`] units: a call under `PCRE2_MATCH_INVALID_UTF` may run the
/// driver twice, the second time on the first fragment, and each run then
/// gets half ([`Linear::wait_run_limit`], which also stays below the limit
/// at which memoization, whose restarts reset the count, would run). A
/// call the linear engine turns away before its automaton ([`Linear::takes`]) does not wait: it is the VM's, under the
/// caller's limits. Out of line and cold: only a pattern's first calls
/// make it.
///
/// TI1, the backstop: a window call never answers with a limit error. A
/// limit error from its VM run (the backstop's match limit: the call is
/// pathological for the VM; or the caller's depth or heap limit, which
/// the linear engine counts its own way, #243) ends the wait and hands
/// the call to the linear engine, with the ovector as the call passed it
/// (the driver writes it only for a match, [`driver::run_with_prefilter`])
/// and the linear engine's cache untouched. The linear engine then
/// answers exactly as it would have with no window; any other answer of
/// the VM's is the linear engine's too (JS3). A linear program has no
/// callouts (`compile`, checked again here), so a run without the caller's
/// handler, abandoned or not, calls out nowhere. A call whose backstop
/// would not bind below the caller's match limit goes to the linear
/// engine at once.
#[cold]
#[inline(never)]
fn wait_on_vm<U: CodeUnit>(
    re: &Regex<U>,
    lin: &Linear,
    subject: &[U],
    start: usize,
    options: &crate::options::MatchOptions,
    scratch: &mut Scratch,
    ovector: &mut [usize],
) -> (r: Waited)
    requires
        start <= subject@.len(),
    ensures
        r matches Waited::Answered(Err(e)) ==> !driver::limit_error(e.code),
        r is Linear ==> final(ovector)@ == old(ovector)@ && final(scratch).linear == old(scratch).linear,
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
{
    if !backstop_binds(re.program(), lin, subject.len() - start, options) || !lin.waits() {
        return Waited::Linear;
    }
    match backstop_run(re, lin, subject, start, options, scratch, ovector) {
        Waited::Linear => {
            lin.end_wait();
            Waited::Linear
        },
        r => r,
    }
}

/// [`wait_on_vm`]'s VM run for a call that found another thread building
/// the pattern (#1258), outside the window: the same backstop, so its
/// answer is the linear engine's (TI1), or `Linear` when the backstop does
/// not apply or the run reached a limit, and the linear engine is to
/// answer once the build is done.
#[cold]
#[inline(never)]
fn backstop_vm<U: CodeUnit>(
    re: &Regex<U>,
    lin: &Linear,
    subject: &[U],
    start: usize,
    options: &crate::options::MatchOptions,
    scratch: &mut Scratch,
    ovector: &mut [usize],
) -> (r: Waited)
    requires
        start <= subject@.len(),
    ensures
        r matches Waited::Answered(Err(e)) ==> !driver::limit_error(e.code),
        r is Linear ==> final(ovector)@ == old(ovector)@ && final(scratch).linear == old(scratch).linear,
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
{
    if !backstop_binds(re.program(), lin, subject.len() - start, options) {
        return Waited::Linear;
    }
    backstop_run(re, lin, subject, start, options, scratch, ovector)
}

/// Whether the backstop bounds a call whose subject has `rest` units
/// from the start offset ([`wait_on_vm`]): a short rest, a call the linear
/// engine takes before its automaton, a cap below the caller's match
/// limit, and no callouts.
fn backstop_binds<U: CodeUnit>(program: &Program<U>, lin: &Linear, rest: usize, options: &crate::options::MatchOptions) -> bool {
    if rest > WAIT_REST || !lin.takes(options, &program.facts) {
        return false;
    }
    let user = driver::lowest(options.limits.match_limit, program.facts.match_limit);
    lin.wait_limit(rest) < user && program.callouts().is_empty()
}

/// The backstop's VM run ([`wait_on_vm`], [`backstop_vm`]): the VM's answer
/// under the linear engine's worst case on the subject, or `Linear` on a
/// limit error, with the ovector and the linear cache as the call passed
/// them.
#[inline(always)]
fn backstop_run<U: CodeUnit>(
    re: &Regex<U>,
    lin: &Linear,
    subject: &[U],
    start: usize,
    options: &crate::options::MatchOptions,
    scratch: &mut Scratch,
    ovector: &mut [usize],
) -> (r: Waited)
    requires
        start <= subject@.len(),
    ensures
        r matches Waited::Answered(Err(e)) ==> !driver::limit_error(e.code),
        r is Linear ==> final(ovector)@ == old(ovector)@ && final(scratch).linear == old(scratch).linear,
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
{
    let rest = subject.len() - start;
    let mut capped = *options;
    // Each driver run counts its own match calls, and a call under
    // MATCH_INVALID_UTF may run twice (`driver::Ran::Again`), so each run
    // gets its share of the cap ([`Linear::wait_run_limit`]).
    capped.limits.match_limit = lin.wait_run_limit(rest);
    // No native attempts (`vm::bt`, which makes its code on a pattern's
    // second VM call): the window's calls are a few, and the linear
    // engine takes the calls after them, so the code would never run.
    capped.options = options.options | crate::options::NO_JIT;
    let r = exec_vm(re, subject, start, &capped, scratch, ovector, CalloutRef(None), true, false);
    match r {
        Err(e) => if driver::is_limit_error(e.code) {
            Waited::Linear
        } else {
            Waited::Answered(Err(e))
        },
        r => Waited::Answered(r),
    }
}

/// The plain route for a call of a plain pattern ([`Program::plain`]) with
/// no callout, outside TIER's window: `driver::run_plain` when the call
/// adds nothing it leaves to the full route (an ANCHORED, ENDANCHORED or
/// partial option, an offset limit, a prefilter in play under the default
/// limits), and when its program has no native search, which `run_plain`
/// asks last (a program whose native code is per attempt only stays,
/// #1902); `None` for a call the full route then runs. Out of line: inlined
/// into [`exec_vm`], and through it into the C API's match call beside
/// the linear engine's path, it took that path registers (md-0 +0.3%
/// under callgrind).
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn plain_route<U: CodeUnit>(
    vm: &VerifiedProgram<U>,
    facts: &PatternFacts,
    start_opt: &driver::StartOpt<U>,
    no_prefilter: bool,
    subject: &[U],
    start: usize,
    options: &crate::options::MatchOptions,
    state: &mut vm::MatchState,
    ovector: &mut [usize],
) -> (r: Option<Result<driver::MatchReport, MatchError>>)
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
        r is None ==> final(ovector)@ == old(ovector)@,
        r matches Some(Err(e)) && crate::driver::limit_error(e.code) ==> final(ovector)@ == old(ovector)@,
        r matches Some(Ok(m)) ==> (m.status == crate::regex::MatchStatus::Matched && vm::witness::wt_prog(&vm.program())
            ==> exists|e: int| #[trigger] vm::witness::matched(&vm.program(), subject@, m.startchar as int, e)),
{
    let limits = &options.limits;
    let opts = options.options;
    if opts & (crate::options::ANCHORED | crate::options::ENDANCHORED | crate::options::PARTIAL_SOFT | crate::options::PARTIAL_HARD) != 0
        || limits.offset_limit != crate::options::UNSET
        || !(no_prefilter || limits.match_limit < crate::defaults::MATCH_LIMIT
            || limits.depth_limit < crate::defaults::DEPTH_LIMIT || limits.heap_limit < crate::defaults::HEAP_LIMIT)
    {
        return None;
    }
    let tracked mut tally = Ghost(driver::WorkTally::none());
    driver::run_plain(vm, *facts, start_opt, subject, start, options, state, ovector, Tracked(&mut tally))
}

/// A call the VM's full route answers ([`run_vm`]): counted in a test
/// build or with the `test-util` feature ([`full_routes`]), nothing
/// otherwise.
#[cfg(not(any(test, feature = "test-util")))]
#[inline(always)]
fn note_full_route() {
}

/// [`note_full_route`] in a test build: the thread's count.
#[cfg(any(test, feature = "test-util"))]
#[verifier::external_body]
fn note_full_route() {
    FULL_ROUTES.with(|c| c.set(c.get() + 1));
}

/// The VM's match ([`exec_in`]'s last engine; [`wait_on_vm`]'s, with
/// `window`). A limit error leaves the ovector as it was (TI1).
///
/// `study_only` searches with the study's start-of-match facts without
/// asking [`Program::start_opt_for`]: [`tier_call`]'s, whose fast-tier
/// program has no others (`finish_tail`'s `Rest::Fast` arm). LLVM does not
/// fold that question for its backstop options, and the test it leaves
/// costs every call before tier-up. The study's facts are named at each
/// use, not once ahead of the plain route: held across `plain_route`, that
/// pointer took a callee-saved register and its moves in `tier_call`.
// (`&mut **b`: an explicit reference to the array, the form Verus coerces
// to a slice.)
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn exec_vm<U: CodeUnit>(
    re: &Regex<U>,
    subject: &[U],
    start: usize,
    options: &crate::options::MatchOptions,
    scratch: &mut Scratch,
    ovector: &mut [usize],
    callout: CalloutRef<'_, U>,
    window: bool,
    study_only: bool,
) -> (r: Result<MatchOutcome, MatchError>)
    requires
        start <= subject@.len(),
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
        r matches Err(e) && crate::driver::limit_error(e.code) ==> final(ovector)@ == old(ovector)@,
        final(scratch).linear == old(scratch).linear,
{
    let (program, info) = re.active();
    exec_vm_on(program, info, subject, start, options, scratch, ovector, callout, window, study_only)
}

/// The compile per branch ([`compile_ordered`]) that a partial match of
/// a pattern whose program reorders a lookbehind's branches
/// ([`reorders`]) runs on, built by the first such call and kept in
/// [`Regex::ordered_cache`]; `None` when that compile failed, for
/// [`exec_in`]'s usual routes (#2437).
#[inline(never)]
fn ordered_of<U: CodeUnit>(re: &Regex<U>) -> Option<&Compiled<U>> {
    let cell = crate::lazy::get_or_init(re.ordered_cache(), || build_ordered(re.pattern(), re.options()));
    match cell {
        Some(c) => Some(&**c),
        None => None,
    }
}

/// [`exec_vm_on`] on the compile per branch `c` ([`ordered_of`]), out of
/// line so that [`exec_in`] keeps one copy of the VM's match.
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn exec_ordered<U: CodeUnit>(
    c: &Compiled<U>,
    subject: &[U],
    start: usize,
    options: &crate::options::MatchOptions,
    scratch: &mut Scratch,
    ovector: &mut [usize],
    callout: CalloutRef<'_, U>,
) -> (r: Result<MatchOutcome, MatchError>)
    requires
        start <= subject@.len(),
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
{
    exec_vm_on(&c.program, &c.info, subject, start, options, scratch, ovector, callout, false, false)
}

/// [`compile_ordered`] of `pattern` under `options`, as the pattern was
/// compiled but with no linear engine (which takes no partial match), no
/// compile recursion guard and no compiled size limit (the pattern has
/// passed both; the program per branch is larger than the merged one, so
/// the caller's limit set at the merged size would fail it): `None` when
/// it fails. The other limits are the pattern's own and read the same
/// pattern, so they pass again; what is left is running out of memory.
fn build_ordered<U: CodeUnit>(pattern: &[U], options: &CompileOptions) -> Option<Box<Compiled<U>>> {
    let mut o = options.clone();
    o.extra_options |= CG_PCRE2_EXTRA_NO_LINEAR;
    o.recursion_guard = None;
    o.max_pattern_compiled_length = crate::options::UNSET;
    match compile_ordered::<U>(pattern, &o) {
        Ok(c) => Some(Box::new(c)),
        Err(_) => None,
    }
}

/// [`exec_vm`] on `program` and its `info`.
#[inline(always)]
#[allow(clippy::too_many_arguments, clippy::explicit_auto_deref)]
fn exec_vm_on<U: CodeUnit>(
    program: &Program<U>,
    info: &Info,
    subject: &[U],
    start: usize,
    options: &crate::options::MatchOptions,
    scratch: &mut Scratch,
    ovector: &mut [usize],
    callout: CalloutRef<'_, U>,
    window: bool,
    study_only: bool,
) -> (r: Result<MatchOutcome, MatchError>)
    requires
        start <= subject@.len(),
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
        r matches Err(e) && crate::driver::limit_error(e.code) ==> final(ovector)@ == old(ovector)@,
        final(scratch).linear == old(scratch).linear,
{
    // Every compiled program has a VM; only test-only objects lack one.
    let vm = match &program.vm {
        Some(vm) => vm,
        None => return Err(MatchError { code: codes::ERROR_INTERNAL, offset: 0 }),
    };
    // A TIER window call runs without the prefilter and does not build it:
    // the window is a pattern's first few calls, each on at most
    // `WAIT_REST` units, and a pattern used only that often (compile churn)
    // would build it for nothing. The linear engine builds it if it needs it.
    let prefilter = if window { None } else { prefilter_for(program, info) };
    if scratch.state.is_none() {
        match new_vm_state() {
            Some(v) => scratch.state = Some(v),
            None => return Err(MatchError { code: codes::ERROR_NOMEMORY, offset: 0 }),
        }
    }
    let state = match &mut scratch.state {
        Some(b) => {
            let a: &mut [vm::MatchState; 1] = &mut **b;
            let s: &mut [vm::MatchState] = a;
            match s.get_mut(0) {
                Some(state) => state,
                None => return Err(MatchError { code: codes::ERROR_INTERNAL, offset: 0 }),
            }
        },
        None => return Err(MatchError { code: codes::ERROR_INTERNAL, offset: 0 }),
    };
    // The driver clears the VM's last mark once it starts (after its
    // argument checks); an error before that is this call's too (#1763).
    state.nomatch_mark = None;
    // The driver clears the callout flags once its checks pass, and the VM
    // sets only `callout::STARTMATCH` and `callout::BACKTRACK` in them, so
    // they are `NOT_BEGUN` only after an error before that (#1766).
    state.callout_flags = NOT_BEGUN;
    // Read only when `!study_only`, so a `study_only` call drops it.
    let for_call = program.start_opt_for(options);
    // The plain route (`plain_route`, out of line); `None` from it is a
    // call the full route then runs.
    let plain = if program.plain && !window && callout.0.is_none() {
        let start_opt = if study_only {
            &program.start_opt
        } else {
            for_call
        };
        plain_route(vm, &program.facts, start_opt, prefilter.is_none(), subject, start, options, state, ovector)
    } else {
        None
    };
    let report = match plain {
        Some(r) => r,
        None => {
            note_full_route();
            run_vm(
                vm,
                program.facts,
                &program.mark_offsets,
                prefilter,
                if study_only {
                    &program.start_opt
                } else {
                    for_call
                },
                program.quiet,
                window,
                subject,
                start,
                options,
                state,
                ovector,
                callout,
            )
        },
    };
    let report = match report {
        Ok(r) => r,
        Err(e) => {
            // #1763: a call the VM ended with an error (a callout's
            // negative return, a limit) leaves the last mark it ran, as
            // upstream's interpreter sets the match data's mark from its
            // `nomatch_mark` for every result but a match.
            // #1766: an error before the driver's checks passed (a UTF
            // error, the early heap limit) leaves no mark of this call.
            if state.callout_flags != NOT_BEGUN {
                if let Ok(m) = mark_offset(&program.mark_offsets, state.nomatch_mark) {
                    scratch.error_mark = m;
                }
                scratch.error_ran = true;
            }
            return Err(e);
        },
    };
    let mark = mark_offset(&program.mark_offsets, report.mark)?;
    Ok(
        MatchOutcome {
            status: report.status,
            captures: report.captures,
            mark,
            startchar: report.startchar,
            leftchar: report.leftchar,
            rightchar: report.rightchar,
        },
    )
}


/// Whether the backtracking JIT's lean entry ([`exec_bt_lean`], BT-E) takes
/// calls of `re`: its VM program's code was made and the entry takes the
/// program (`vm::bt::lean_ready`).
/// The C API asks it for a `pcre2_jit_match` call the one-pass entry
/// leaves to the matcher.
#[inline(always)]
pub(crate) fn bt_lean_ready<U: CodeUnit>(re: &Regex<U>) -> bool {
    match &re.program().vm {
        Some(vm) => vm::bt::lean_ready(vm),
        None => false,
    }
}

/// A new VM match state ([`Scratch::state`]), or `None` when memory runs
/// out. Stable Rust has no fallible `Box::new` (#1658), so the state is
/// put in a vector of one with room for exactly one, whose buffer becomes
/// the box (`budget::boxed_one`). The box stays one pointer, so the match
/// data block keeps ABI-030's size.
fn new_vm_state() -> (r: Option<Box<[vm::MatchState; 1]>>)
{
    let mut one: Vec<vm::MatchState> = Vec::new();
    if crate::budget::try_reserve_exact(&mut one, 1).is_err() || crate::budget::capacity(&one) != 1 {
        return None;
    }
    crate::budget::push_within(&mut one, vm::MatchState::new());
    crate::budget::boxed_one(one)
}

/// A `pcre2_jit_match` call the backtracking JIT's lean entry answers
/// (BT-E, `driver::run_lean`), or `None` for [`exec_in`]. A pattern with a
/// linear program is always [`exec_in`]'s, and so is a call without
/// `driver::lean_options`. The gate then rules out a call, as
/// [`exec_in`]'s does; the required unit's check is left to the start
/// scans, which make it again.
// (`match` for `?`, and `&mut **b`: the verified code is written in the
// forms Verus specifies.)
#[allow(clippy::question_mark, clippy::explicit_auto_deref)]
#[inline(never)]
pub(crate) fn exec_bt_lean<U: CodeUnit>(
    re: &Regex<U>,
    subject: &[U],
    start: usize,
    options: &crate::options::MatchOptions,
    scratch: &mut Scratch,
    ovector: &mut [usize],
) -> (r: Option<Result<MatchOutcome, MatchError>>)
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
        r matches Some(Err(e)) ==> e.offset == 0,
{
    #[cfg(any(test, feature = "test-util"))]
    vm::bt::note_lean_entry();
    let program = re.program();
    proof {
        use_type_invariant(program);
    }
    // Before the gate, as `match_in`'s argument checks come before
    // `exec_in`'s: a call the matcher refuses with an error (an offset
    // limit without `PCRE2_USE_OFFSET_LIMIT`) is not the gate's to answer.
    if program.linear.is_some() || start > subject.len() || !driver::lean_options(options) {
        return None;
    }
    let vm = match &program.vm {
        Some(vm) => vm,
        None => return None,
    };
    let nomatch = MatchOutcome {
        status: crate::regex::MatchStatus::NoMatch,
        captures: 0,
        mark: None,
        startchar: 0,
        leftchar: 0,
        rightchar: 0,
    };
    if program.gate.rejects(subject, start, options) {
        return Some(Ok(nomatch));
    }
    if scratch.state.is_none() {
        match new_vm_state() {
            Some(v) => scratch.state = Some(v),
            None => return Some(Err(MatchError { code: codes::ERROR_NOMEMORY, offset: 0 })),
        }
    }
    let state = match &mut scratch.state {
        Some(b) => {
            let a: &mut [vm::MatchState; 1] = &mut **b;
            let s: &mut [vm::MatchState] = a;
            match s.get_mut(0) {
                Some(state) => state,
                None => return None,
            }
        },
        None => return None,
    };
    match driver::run_lean(vm, &program.facts, &program.lean, program.start_opt_for(options), subject, start, options, state, ovector) {
        Some(Ok(report)) => Some(
            Ok(
                MatchOutcome {
                    status: report.status,
                    captures: report.captures,
                    mark: None,
                    startchar: report.startchar,
                    leftchar: report.leftchar,
                    rightchar: report.rightchar,
                },
            ),
        ),
        Some(Err(e)) => Some(Err(e)),
        None => None,
    }
}

impl Scratch {
    /// Whether the last call's linear search ran as a group-0 search whose
    /// groups CAP writes from the span (`linear::cap_pre`).
    #[inline(always)]
    pub(crate) fn cap_pending(&self) -> bool {
        self.linear.cap_pending()
    }

    /// Clears [`Scratch::cap_pending`]: a call starts with nothing for CAP
    /// to write.
    #[inline(always)]
    pub(crate) fn cap_clear(&mut self) {
        self.linear.cap_clear();
    }

    /// Clears [`Scratch::error_mark`]: a call starts with no mark from an
    /// error.
    #[inline(always)]
    pub(crate) fn clear_error_mark(&mut self) {
        self.error_mark = None;
        self.error_ran = false;
    }

    /// The mark the last call left if the VM ended it with an error
    /// ([`exec_vm`]), else `None`.
    #[inline(always)]
    pub(crate) fn error_mark(&self) -> Option<usize> {
        self.error_mark
    }

    /// Whether the VM ended the last call with an error after the call's
    /// argument, UTF and heap checks ([`Scratch::error_ran`], #1766).
    #[inline(always)]
    pub(crate) fn error_ran(&self) -> bool {
        self.error_ran
    }
}

/// After a call whose linear search CAP ran as a group-0 search
/// (`linear::cap_pre`): writes the match's groups from its span and
/// `subject`, within it (`linear::cap_done`). `matched` is whether the
/// call matched.
#[cold]
#[inline(never)]
pub(crate) fn cap_done<U: CodeUnit>(
    re: &Regex<U>,
    scratch: &mut Scratch,
    matched: bool,
    ovector: &mut [usize],
    subject: &[U],
) -> (r: Result<(), MatchError>)
    ensures
        crate::driver::ov_within(old(ovector)@, final(ovector)@, subject@.len() as int),
{
    match re.program().linear() {
        // The linear engine is 8-bit only (design 4.9 rule 6).
        Some(lin) => match crate::driver::as_bytes(subject) {
            Some(bytes) => linear::cap_done(lin, &mut scratch.linear, matched, ovector, bytes),
            None => {
                scratch.linear.cap_clear();
                Err(MatchError { code: codes::ERROR_INTERNAL, offset: 0 })
            },
        },
        None => Ok(()),
    }
}

} // verus!

/// The full compile of `pattern`, as a fast-tier pattern's tier-up makes it
/// ([`finish`] without `fast`), for the tests that inspect it.
#[cfg(test)]
pub(crate) fn compile_full<U: CodeUnit>(
    pattern: &[U],
    options: &CompileOptions,
) -> Result<Compiled<U>, CompileError> {
    finish(
        pattern,
        front::<U>(pattern, options)?,
        options,
        false,
        true,
        false,
    )
}

#[cfg(any(test, feature = "test-util"))]
impl Scratch {
    /// [`linear::Cache::cap_mark_for_tests`].
    pub(crate) fn cap_mark_for_tests(&mut self) {
        self.linear.cap_mark_for_tests();
    }
}

#[cfg(any(test, feature = "test-util"))]
std::thread_local! {
    /// The calls the VM's full route answered on this thread
    /// ([`note_full_route`]).
    static FULL_ROUTES: core::cell::Cell<u32> = const { core::cell::Cell::new(0) };
}

/// The calls the VM's full route has answered on this thread.
#[cfg(any(test, feature = "test-util"))]
pub(crate) fn full_routes() -> u32 {
    FULL_ROUTES.with(core::cell::Cell::get)
}

#[cfg(test)]
impl<U: CodeUnit> Program<U> {
    /// The start-of-match checks made before either engine runs.
    /// Whether the VM answers the pattern's calls the plain way
    /// ([`Program::plain`]).
    pub(crate) fn plain(&self) -> bool {
        self.plain
    }

    pub(crate) fn gate(&self) -> &driver::Gate<U> {
        &self.gate
    }

    /// Sets the required code unit check's profile ([`Program::req_profile`]).
    pub(crate) fn set_req_profile(&self, state: u32) {
        self.req_profile.store(state, Ordering::Relaxed);
    }

    /// The required code unit check's profile or decision.
    pub(crate) fn req_profile(&self) -> u32 {
        self.req_profile.load(Ordering::Relaxed)
    }
}

/// The required code unit's check before either engine (design 9,
/// `Gate::check_required`, [`exec_in`]): it answers as upstream's check
/// before its first attempt, and a call answers the same with it, without
/// it, and while its profile runs.
#[cfg(test)]
mod required_check_tests {
    use super::*;
    use crate::options::{
        ANCHORED, CASELESS, FIRSTLINE, MULTILINE, MatchOptions, NO_START_OPTIMIZE, NOTBOL,
        NOTEMPTY, NOTEMPTY_ATSTART, NOTEOL, PARTIAL_HARD, PARTIAL_SOFT, UNSET,
    };
    use crate::regex::{MatchState, MatchStatus};

    /// The callouts a match makes: the number and the current position.
    struct Calls(Vec<(u32, usize)>);

    impl vm::CalloutHandler<u8> for Calls {
        fn callout(&mut self, block: &vm::CalloutBlock<'_, u8>) -> i32 {
            self.0.push((block.number, block.current_position));
            0
        }
    }

    /// What a call shows: its outcome or error code, the ovector and the
    /// callouts.
    type Seen = (Result<MatchOutcome, i32>, Vec<usize>, Vec<(u32, usize)>);

    fn run(re: &Regex, subject: &[u8], start: usize, mo: &MatchOptions) -> Seen {
        let mut st = MatchState::new();
        let mut ov = vec![UNSET; 2 * (re.capture_count() as usize + 1)];
        let mut calls = Calls(Vec::new());
        let r = re.match_with_callout(subject, start, mo, &mut st, &mut ov, Some(&mut calls));
        (r.map_err(|e| e.code), ov, calls.0)
    }

    fn limits(match_limit: u32, depth_limit: u32, heap_limit: u32) -> MatchOptions {
        let mut mo = MatchOptions::default();
        mo.limits.match_limit = match_limit;
        mo.limits.depth_limit = depth_limit;
        mo.limits.heap_limit = heap_limit;
        mo
    }

    fn compile(pattern: &[u8], options: u32) -> Regex {
        Regex::new_tiered_up(pattern, &CompileOptions::with_options(options)).unwrap()
    }

    /// The check on and off, and its profile running, answer every call
    /// the same: patterns for the linear engine and for the VM alone
    /// (callouts, a mark, a backreference, a lookbehind, nested repeats),
    /// under the compile options that move the start-of-match facts, at
    /// start offsets through subjects with and without the unit, under the
    /// match options and limits the check must leave alone.
    #[test]
    fn the_check_answers_as_the_search() {
        // No TIER window: a window's VM answer and the linear engine's
        // differ in `rightchar` (ABI-013), so the three runs of a call
        // compare the same engine's answers wherever the window ends.
        crate::linear::tier_off_for_tests();
        let patterns: [&[u8]; 15] = [
            br"^[a-zA-Z0-9.!#$%&'*+\/=?^_`{|}~-]+@[a-zA-Z0-9](?:[a-zA-Z0-9-]{0,61}[a-zA-Z0-9])?$",
            br"(?C1)a.*z",
            br"(?C1)^a.*z",
            br"(*MARK:m)a(?:b|c).*z",
            br"(a+)+z",
            br"(a)\1.*z",
            br"(?C1)(?<=z)a.*y",
            br"a\Kb.*z",
            br"(\d+)-(\d+)",
            br"^## (.*)$",
            br"\*\*(.+?)\*\*",
            br"(*UTF)(?C1)\x{e9}.*z",
            br"(*NO_START_OPT)(?C1)a.*z",
            br"(?C1)a(?=.*z)",
            // Recursion: under UTF the gate's other checks do not apply
            // (`utf_check` is `None`), and the required unit keeps its own
            // subject check (`req_utf_check`, #1882).
            br"(a(?1)?b)",
        ];
        let subjects: [&[u8]; 15] = [
            b"",
            b"abc",
            b"abcz",
            b"zabc",
            b"xyzabc",
            b"aaaaaaaa",
            b"a\nbz",
            b"user.1@example.com",
            b"not-an-email-1",
            b"AbZ",
            b"## hi\n**b**",
            b"aab12-34",
            b"ab\xffz",
            b"\xffabc",
            b"\xc3\xa9abz",
        ];
        let options = [
            0,
            NOTBOL,
            NOTEOL,
            PARTIAL_SOFT,
            PARTIAL_HARD,
            ANCHORED,
            NOTEMPTY,
            NOTEMPTY_ATSTART,
        ];
        let tight = [
            limits(1, 1, u32::MAX),
            limits(0, 0, u32::MAX),
            limits(u32::MAX, u32::MAX, 0),
            limits(u32::MAX, u32::MAX, 1),
        ];
        let (mut compared, mut fired, mut utf_fired) = (0, 0, 0);
        for p in patterns {
            for copts in [
                0,
                NO_START_OPTIMIZE,
                FIRSTLINE,
                CASELESS,
                MULTILINE,
                crate::options::UTF,
                crate::options::UTF | crate::options::MATCH_INVALID_UTF,
            ] {
                let re = compile(p, copts);
                let program = re.program();
                for s in subjects {
                    let mut starts = vec![0, 1, s.len() / 2, s.len()];
                    starts.retain(|&k| k <= s.len());
                    starts.dedup();
                    for start in starts {
                        let mut calls: Vec<MatchOptions> = options
                            .iter()
                            .map(|&o| MatchOptions::with_options(o))
                            .collect();
                        calls.extend(tight);
                        for mo in &calls {
                            if program.gate().check_required(s, start, mo) == Some(true) {
                                fired += 1;
                                if copts & crate::options::UTF != 0 {
                                    utf_fired += 1;
                                }
                            }
                            let mut seen = Vec::new();
                            for state in [REQ_DECIDED, REQ_DECIDED | REQ_ON, 0] {
                                program.set_req_profile(state);
                                seen.push(run(&re, s, start, mo));
                            }
                            for k in 1..seen.len() {
                                assert_eq!(
                                    seen[k],
                                    seen[0],
                                    "{:?} (options {copts:#x}) on {:?} at {start}, {mo:?}: got = check {k}, wanted = no check",
                                    String::from_utf8_lossy(p),
                                    String::from_utf8_lossy(s)
                                );
                            }
                            compared += 1;
                        }
                    }
                }
            }
        }
        assert!(
            fired > 1000,
            "the check fired: got = {fired}, wanted = more than 1000 of {compared}"
        );
        assert!(
            utf_fired > 300,
            "the check fired under UTF: got = {utf_fired}, wanted = more than 300"
        );
    }

    /// Upstream's answers (pcre2test 10.49) where its required code unit
    /// check decides, with the check on: no callout or mark from a call it
    /// rules out; partial matching, `PCRE2_NO_START_OPTIMIZE` and a rest of
    /// `REQ_CU_MAX` units or more skip it; a match or depth limit of 0 does
    /// not trip.
    #[test]
    fn the_check_answers_as_upstream() {
        let no_match = |mark| {
            Ok(MatchOutcome {
                status: MatchStatus::NoMatch,
                captures: 0,
                mark,
                startchar: 0,
                leftchar: 0,
                rightchar: 0,
            })
        };
        let status = |seen: &Seen| seen.0.map(|o| o.status);
        let a4998 = vec![b'a'; 4998];
        let a5000 = vec![b'a'; 5000];
        let a39 = vec![b'a'; 39];
        let d = MatchOptions::default();
        let ps = MatchOptions::with_options(PARTIAL_SOFT);
        let ph = MatchOptions::with_options(PARTIAL_HARD);
        for profiled in [false, true] {
            let check = |p: &[u8], copts| {
                let re = compile(p, copts);
                re.program()
                    .set_req_profile(if profiled { 0 } else { REQ_DECIDED | REQ_ON });
                re
            };
            let re = check(br"(?C1)a.*z", 0);
            let seen = run(&re, b"abc", 0, &d);
            assert_eq!((seen.0, seen.2), (no_match(None), vec![]), "abc");
            let seen = run(&re, b"abc", 0, &ps);
            assert_eq!(
                (status(&seen), seen.2),
                (Ok(MatchStatus::Partial), vec![(1, 0), (1, 3)]),
                "abc, partial soft"
            );
            let seen = run(&re, b"abc", 0, &ph);
            assert_eq!(
                (status(&seen), seen.2),
                (Ok(MatchStatus::Partial), vec![(1, 0)]),
                "abc, partial hard"
            );
            let seen = run(&re, b"abcz", 0, &d);
            assert_eq!(
                (status(&seen), seen.2),
                (Ok(MatchStatus::Matched), vec![(1, 0)]),
                "abcz"
            );
            assert_eq!(run(&re, b"xyzabc", 3, &d).2, vec![], "xyzabc at 3");
            assert_eq!(
                run(&re, b"abc", 0, &limits(0, u32::MAX, u32::MAX)).0,
                no_match(None),
                "match limit 0"
            );
            assert_eq!(
                run(&re, b"abc", 0, &limits(u32::MAX, 0, u32::MAX)).0,
                no_match(None),
                "depth limit 0"
            );
            let seen = run(&check(br"(?C1)a.*z", NO_START_OPTIMIZE), b"abc", 0, &d);
            assert_eq!(
                (seen.0, seen.2),
                (no_match(None), vec![(1, 0), (1, 1), (1, 2), (1, 3)]),
                "abc, no start optimize"
            );
            let re = check(br"(*MARK:m)a(?:b|c).*z", 0);
            assert_eq!(run(&re, b"abc", 0, &d).0, no_match(None), "mark");
            let re = check(br"(*MARK:m)a(?:b|c).*z", NO_START_OPTIMIZE);
            assert!(
                run(&re, b"abc", 0, &d).0.unwrap().mark.is_some(),
                "mark, no start optimize"
            );
            let re = check(br"(a+)+z", 0);
            assert_eq!(
                run(&re, &a39, 0, &limits(1, u32::MAX, u32::MAX)).0,
                no_match(None),
                "(a+)+z, match limit 1"
            );
            let re = check(br"(?C1)^a.*z", 0);
            assert_eq!(run(&re, &a4998, 0, &d).2, vec![], "4998 units");
            assert_eq!(run(&re, &a5000, 0, &d).2, vec![(1, 0)], "5000 units");
            // Anchored at match time: the same bound, where an unanchored
            // search scans 1000 times as far.
            let re = check(br"(?C1)a.*z", 0);
            let anchored = MatchOptions::with_options(ANCHORED);
            assert_eq!(
                run(&re, &a5000[..4999], 0, &anchored).2,
                vec![],
                "4999 units, anchored"
            );
            assert_eq!(
                run(&re, &a5000, 0, &anchored).2,
                vec![(1, 0)],
                "5000 units, anchored"
            );
            assert_eq!(run(&re, &a5000, 0, &d).2, vec![], "5000 units, unanchored");
            assert_eq!(
                run(&check(br"(?C1)a.*z", FIRSTLINE), b"b\nabc", 0, &d).2,
                vec![],
                "firstline"
            );
            let re = check(br"(?C1)a.*z", CASELESS);
            assert_eq!(run(&re, b"ABC", 0, &d).2, vec![], "caseless ABC");
            assert_eq!(
                status(&run(&re, b"ABZ", 0, &d)),
                Ok(MatchStatus::Matched),
                "caseless ABZ"
            );
            assert_eq!(
                run(&check(br"(?C1)a(?=.*z)", 0), b"abc", 0, &d).2,
                vec![(1, 0)],
                "lookahead"
            );
            assert_eq!(
                run(&check(br"(?C1)(?<=z)a.*y", 0), b"zab", 1, &d).2,
                vec![],
                "lookbehind at 1"
            );
            let re = check("(*UTF)(?C1)\u{e9}.*z".as_bytes(), 0);
            assert_eq!(run(&re, "\u{e9}abc".as_bytes(), 0, &d).2, vec![], "UTF");
            // A UTF pattern's subject is checked before the unit is looked
            // for, so an invalid one is the UTF error with the unit missing
            // or not.
            for s in [&b"\xff"[..], b"\xffa", b"\xffaz"] {
                assert_eq!(
                    run(&check(br"(*UTF)a.*z", 0), s, 0, &d).0,
                    Err(codes::ERROR_UTF8_ERR21),
                    "(*UTF)a.*z on {s:?}"
                );
                assert_eq!(
                    run(&check(br"a.*z", crate::options::UTF), s, 0, &d).0,
                    Err(codes::ERROR_UTF8_ERR21),
                    "a.*z, utf, on {s:?}"
                );
            }
            // A UTF pattern keeps the check: a valid subject without the
            // unit is no match before any attempt (a match limit of 1 does
            // not trip), an invalid one is the error its subject check
            // gives, from the longest lookbehind before the start, and
            // under NO_UTF_CHECK there is no check.
            let one = limits(1, u32::MAX, u32::MAX);
            let re = check(br"a.*z", crate::options::UTF);
            assert_eq!(
                re.program().gate().check_required(b"abc", 0, &d),
                Some(true),
                "a.*z, utf: the check applies"
            );
            assert_eq!(
                run(&re, b"abc", 0, &one).0,
                no_match(None),
                "a.*z, utf, match limit 1"
            );
            let mut bad = vec![b'a'; 100];
            bad.push(0xff);
            assert_eq!(
                run(&re, &bad, 0, &one).0,
                Err(codes::ERROR_UTF8_ERR21),
                "a.*z, utf, on 100 a and \\xff"
            );
            let nocheck = MatchOptions::with_options(crate::options::NO_UTF_CHECK);
            assert_eq!(
                run(&re, &bad, 0, &nocheck).0,
                no_match(None),
                "no UTF check"
            );
            assert_eq!(
                re.program().gate().check_required(&bad, 0, &nocheck),
                Some(true),
                "no UTF check: the check applies"
            );
            // Recursion: the gate's other checks do not apply under UTF,
            // and the required unit keeps its own subject check (#1882).
            // Upstream (10.49, interpreter and JIT): no match on "zz", the
            // UTF error on "\xff", no match under NO_UTF_CHECK.
            let re = check(br"(a(?1)?b)", crate::options::UTF);
            assert_eq!(
                re.program().gate().check_required(b"zz", 0, &d),
                Some(true),
                "(a(?1)?b), utf: the check applies"
            );
            assert_eq!(
                run(&re, b"zz", 0, &one).0,
                no_match(None),
                "(a(?1)?b), utf, match limit 1"
            );
            assert_eq!(
                re.program().gate().check_required(b"\xff", 0, &d),
                None,
                "(a(?1)?b), utf, on \\xff: the engines report the error"
            );
            assert_eq!(
                run(&re, b"\xff", 0, &d).0,
                Err(codes::ERROR_UTF8_ERR21),
                "(a(?1)?b), utf, on \\xff"
            );
            assert_eq!(
                run(&re, b"\xff", 0, &nocheck).0,
                no_match(None),
                "(a(?1)?b), utf, on \\xff, no UTF check"
            );
            let re = check(br"(?<=#)a.*z", crate::options::UTF);
            assert_eq!(
                run(&re, b"\xff#abc", 1, &one).0,
                Err(codes::ERROR_UTF8_ERR21),
                "lookbehind, \\xff before the start"
            );
            assert_eq!(
                run(&re, "caf\u{e9}abc".as_bytes(), 4, &one).0,
                Err(codes::ERROR_BADUTFOFFSET),
                "lookbehind, a start inside a character"
            );
            assert_eq!(
                run(&re, b"#abc", 1, &one).0,
                no_match(None),
                "lookbehind, valid"
            );
            // Under MATCH_INVALID_UTF the subject's check reports no error,
            // and the bound is the anchored one for a pattern anchored at
            // compile, whose gate is not anchored there: upstream scans
            // each fragment shorter than it, and makes the attempt in a
            // fragment of 5,000 units.
            let invalid = crate::options::UTF | crate::options::MATCH_INVALID_UTF;
            let re = check(br"a.*z", invalid);
            assert_eq!(
                run(&re, b"ab\xffc", 0, &one).0,
                no_match(None),
                "a.*z, invalid utf"
            );
            let fragments = |n| {
                let mut s = vec![b'a'; 100];
                s.push(0xff);
                s.extend(core::iter::repeat_n(b'a', n));
                s
            };
            let re = check(br"a.*z", invalid | ANCHORED);
            assert_eq!(
                run(&re, &fragments(4000), 0, &one).0,
                no_match(None),
                "a.*z, invalid utf, anchored, fragments of 100 and 4000"
            );
            assert_eq!(
                run(&re, &fragments(5000), 0, &one).0,
                Err(codes::ERROR_MATCHLIMIT),
                "a.*z, invalid utf, anchored, fragments of 100 and 5000"
            );
            // A heap limit of the pattern's own below the default is
            // reached before the unit is looked for, as a caller's is.
            for s in [&b"12.34"[..], b"12-34"] {
                assert_eq!(
                    run(&check(br"(*LIMIT_HEAP=0)(\d+)-(\d+)", 0), s, 0, &d).0,
                    Err(codes::ERROR_HEAPLIMIT),
                    "(*LIMIT_HEAP=0) on {s:?}"
                );
            }
            assert_eq!(
                run(
                    &check(br"(*LIMIT_HEAP=0)a.*z", NO_START_OPTIMIZE),
                    b"abc",
                    0,
                    &d
                )
                .0,
                Err(codes::ERROR_HEAPLIMIT),
                "(*LIMIT_HEAP=0), no start optimize"
            );
            assert_eq!(
                run(&check(br"(*LIMIT_HEAP=1)(\d+)-(\d+)", 0), b"12.34", 0, &d).0,
                no_match(None),
                "(*LIMIT_HEAP=1)"
            );
        }
    }

    /// The profile: 64 calls whose subjects lack the unit at least 6 times
    /// keep the check, fewer drop it, and a pattern without a required unit
    /// starts decided without it.
    #[test]
    fn the_profile_decides_from_64_calls() {
        let d = MatchOptions::default();
        for (absent, on) in [(64, true), (6, true), (5, false), (0, false)] {
            let re = compile(br"a.*z", 0);
            assert_eq!(re.program().req_profile(), 0, "before the profile");
            for k in 0..REQ_PROFILE_CALLS {
                let s: &[u8] = if k < absent { b"abc" } else { b"abcz" };
                run(&re, s, 0, &d).0.unwrap();
            }
            let want = if on {
                REQ_DECIDED | REQ_ON
            } else {
                REQ_DECIDED
            };
            assert_eq!(
                re.program().req_profile(),
                want,
                "{absent} of 64 absent: got = {:#x}, wanted = {want:#x}",
                re.program().req_profile()
            );
            // Calls the check does not apply to are not counted.
            let re = compile(br"a.*z", 0);
            for _ in 0..REQ_PROFILE_CALLS {
                run(&re, b"abc", 0, &MatchOptions::with_options(PARTIAL_SOFT))
                    .0
                    .unwrap();
            }
            assert_eq!(
                re.program().req_profile(),
                0,
                "partial calls: got = counted, wanted = not"
            );
        }
        assert_eq!(
            compile(br"a*", 0).program().req_profile(),
            REQ_DECIDED,
            "no required unit"
        );
        assert_eq!(
            compile(br"a.*z", NO_START_OPTIMIZE).program().req_profile(),
            REQ_DECIDED,
            "no start optimize"
        );
    }
}

/// EO1's pre-cut pin: `Regex::new` cuts an error's offset to the pattern's
/// length, which hides a stage that goes past it from every check of the
/// final offset. These read the pipeline's own offset.
#[cfg(test)]
mod error_offset_tests {
    use super::*;
    use crate::options::{NO_UTF_CHECK, UTF};

    #[test]
    fn pipeline_offsets_stay_within_the_pattern() {
        for (pattern, options) in [
            (&b"("[..], 0),
            (b"\\", 0),
            (b"[a", 0),
            (b"(?<n", 0),
            (b"a\\x{", 0),
            (b"a\\o{", 0),
            (b"a\\N{U+", UTF),
            (b"(?(VERSION=1", 0),
            (b"(*LIMIT_HEAP=", 0),
            (b"(?C\"x", 0),
            (b"a{2,1}", 0),
            (b"(?<=a+)b", 0),
            (b"ab\xc3", UTF),
            (b"ab\xc3", UTF | NO_UTF_CHECK),
            (b"(\xe2\x82", UTF | NO_UTF_CHECK),
        ] {
            let mut co = CompileOptions::with_options(options);
            co.options = co.effective_options();
            match compile::<u8>(pattern, &co) {
                Err(e) => assert!(
                    e.offset <= pattern.len(),
                    "{pattern:?}: offset {}",
                    e.offset
                ),
                // An unchecked invalid pattern may compile (design 5.3).
                Ok(_) => assert_eq!(options & NO_UTF_CHECK, NO_UTF_CHECK, "{pattern:?}"),
            }
        }
    }
}

// The start-of-match checks (`driver::Gate::new`, verus/theorems/SO1.md)
// keep every fact the study and the IR give for the patterns the gate is
// for: nginx's regex locations (bench/consumers/nginx/routes.txt) and the
// benchmarks' anchored patterns. A dropped fact costs a call the gate
// could have ruled out, so this pins that the checks cost the match path
// nothing there.
#[cfg(test)]
mod gate_check_tests {
    use super::*;
    use crate::options::CASELESS;

    /// The gate as it was made before its facts were checked: the study's
    /// minimum length, the first code unit pair or start bitmap of an
    /// anchored pattern, and the IR's leading literal run.
    fn unchecked<U: CodeUnit>(c: &Compiled<U>, lead: driver::Lead) -> driver::Gate<U> {
        let facts = &c.program.facts;
        let vm = c.program.vm.as_ref().unwrap();
        let p = vm.as_program();
        let start_opt = &c.program.start_opt;
        let anchored = facts.anchored || p.compile_options & crate::options::ANCHORED != 0;
        let own_limits = facts.match_limit.is_some()
            || facts.depth_limit.is_some()
            || facts.heap_limit.is_some();
        let own_heap_low = facts
            .heap_limit
            .is_some_and(|h| h < crate::defaults::HEAP_LIMIT);
        let bit = |bits: &mut [u8; 32], c: u32| {
            let b = u8::try_from(c).unwrap_or(u8::MAX);
            bits[usize::from(b / 8)] |= 1 << (b & 7);
        };
        driver::Gate {
            on: !own_heap_low,
            min_length: start_opt.min_length,
            anchored,
            starts: if !anchored {
                None
            } else {
                match start_opt.first {
                    Some((a, b)) => {
                        let mut bits = [0u8; 32];
                        bit(&mut bits, a.value());
                        bit(&mut bits, b.value());
                        Some(bits)
                    }
                    None => start_opt.bitmap,
                }
            },
            _unit: core::marker::PhantomData,
            lead: if c.program.prefilter_ok && !own_limits && matches!(U::WIDTH, Width::W8) {
                lead.seal()
            } else {
                driver::Lead::default()
            },
            req: if own_heap_low { None } else { start_opt.req },
            req_anchored: anchored,
            utf_check: None,
            req_utf_check: None,
        }
    }

    /// The compiled pattern and the gate it would have had unchecked.
    fn gates<U: CodeUnit>(pattern: &[U], options: u32) -> (driver::Gate<U>, driver::Gate<U>) {
        let mut co = CompileOptions::with_options(options);
        co.options = co.effective_options();
        // The full compile, as a fast-tier pattern's tier-up makes it.
        let c = compile_full::<U>(pattern, &co).unwrap();
        let mut ir = parse_and_lower(pattern, &co).unwrap();
        let mut info = basic_info(&ir, &co, U::WIDTH).unwrap();
        crate::analysis::run_width(&mut ir, &co, &mut info, U::WIDTH).unwrap();
        let old = unchecked(&c, lead_of(&ir));
        (c.program.gate, old)
    }

    fn same<U: CodeUnit>(a: &driver::Gate<U>, b: &driver::Gate<U>) -> bool {
        a.on == b.on
            && a.min_length == b.min_length
            && a.anchored == b.anchored
            && a.starts == b.starts
            && a.lead == b.lead
    }

    #[test]
    fn gate_checks_keep_the_routes_facts() {
        let routes = include_str!("../../../bench/consumers/nginx/routes.txt");
        let mut n = 0;
        let (mut with_min, mut with_starts, mut with_lead) = (0, 0, 0);
        for line in routes
            .lines()
            .filter(|l| !l.starts_with('#') && !l.is_empty())
        {
            let (modifier, re) = line.split_once('\t').unwrap();
            let options = if modifier == "~*" { CASELESS } else { 0 };
            let (gate, old) = gates(re.as_bytes(), options);
            assert!(
                same(&gate, &old),
                "{line}: checked {gate:?}, unchecked {old:?}"
            );
            n += 1;
            if gate.on && gate.min_length > 0 {
                with_min += 1;
            }
            if gate.starts.is_some() {
                with_starts += 1;
            }
            if gate.lead.len > 0 {
                with_lead += 1;
            }
        }
        // Not vacuous: most routes are anchored, with a first unit and a
        // literal run.
        assert!(n > 40);
        assert!(with_min == n, "{with_min} of {n}");
        assert!(with_starts > 40, "{with_starts} of {n}");
        assert!(with_lead > 40, "{with_lead} of {n}");
        for p in [
            &b"^(\\d+)-(\\d+)$"[..],
            b"(?i)^[a-z_][a-z0-9_]{2,31}$",
            b"^(\\d{4})-(\\d{2})",
            b"^/api/v1/users",
            b"(?i)^/static/",
            b"(\\w+)@(\\w+)\\.(com|org)",
        ] {
            let (gate, old) = gates(p, 0);
            assert!(
                same(&gate, &old),
                "{p:?}: checked {gate:?}, unchecked {old:?}"
            );
        }
    }

    // A first class with members above 255 (16- and 32-bit) keeps the
    // study's bitmap: units above 255 test bit 255. Classes with
    // properties (UCP) are checked too, where the study gives no bitmap.
    #[test]
    fn gate_checks_keep_wide_and_property_classes() {
        let wide = |p: &str| -> Vec<u16> { p.encode_utf16().collect() };
        for p in [
            "^[a\\x{100}]x",
            "^[\\x{100}-\\x{2000}b]",
            "^[a-c\\x{3b1}]+y",
        ] {
            let (gate, old) = gates(&wide(p), 0);
            assert!(old.starts.is_some(), "{p}: the study has a bitmap");
            assert!(
                same(&gate, &old),
                "{p}: checked {gate:?}, unchecked {old:?}"
            );
            let units: Vec<u32> = p.chars().map(u32::from).collect();
            let (gate, old) = gates(&units, 0);
            assert!(
                same(&gate, &old),
                "{p} (32-bit): checked {gate:?}, unchecked {old:?}"
            );
        }
        let (gate, old) = gates(&wide("^[^a]x"), 0);
        assert!(same(&gate, &old), "checked {gate:?}, unchecked {old:?}");
        for p in [
            &b"(*UCP)^[\\p{Lu}]x"[..],
            b"(*UCP)^[\\w-]+=",
            b"(*UCP)^[^\\d]",
        ] {
            let (gate, old) = gates(p, 0);
            assert!(
                same(&gate, &old),
                "{p:?}: checked {gate:?}, unchecked {old:?}"
            );
        }
    }

    // A first caseless set (a letter with more than one other case, 16- and
    // 32-bit UCP) and a first `\R` keep the study's bitmap. Repeated, they
    // drop it: a run's first unit is read only for the one-unit items.
    #[test]
    fn gate_checks_keep_sets_and_newlines() {
        for p in ["(*UCP)(?i)^kx", "(*UCP)(?i)^st"] {
            let units: Vec<u16> = p.encode_utf16().collect();
            let (gate, old) = gates(&units, 0);
            assert!(old.starts.is_some(), "{p}: the study has a bitmap");
            assert!(
                same(&gate, &old),
                "{p}: checked {gate:?}, unchecked {old:?}"
            );
            let units: Vec<u32> = p.chars().map(u32::from).collect();
            let (gate, old) = gates(&units, 0);
            assert!(old.starts.is_some(), "{p} (32-bit): the study has a bitmap");
            assert!(
                same(&gate, &old),
                "{p} (32-bit): checked {gate:?}, unchecked {old:?}"
            );
        }
        for p in [&b"^\\Rx"[..], b"(*BSR_ANYCRLF)^\\Ry", b"^\\R"] {
            let (gate, old) = gates(p, 0);
            assert!(old.starts.is_some(), "{p:?}: the study has a bitmap");
            assert!(
                same(&gate, &old),
                "{p:?}: checked {gate:?}, unchecked {old:?}"
            );
        }
        let units: Vec<u16> = "^\\Rz".encode_utf16().collect();
        let (gate, old) = gates(&units, 0);
        assert!(
            old.starts.is_some() && same(&gate, &old),
            "checked {gate:?}, unchecked {old:?}"
        );
        let units: Vec<u16> = "(*UCP)(?i)^s+t".encode_utf16().collect();
        let (gate, old) = gates(&units, 0);
        assert!(old.starts.is_some() && gate.starts.is_none(), "{gate:?}");
        let (gate, old) = gates(&b"^\\R+y"[..], 0);
        assert!(old.starts.is_some() && gate.starts.is_none(), "{gate:?}");
    }

    // A checker that cannot get its table drops its fact, and compiling
    // and matching go on (design 6, rule 7).
    #[test]
    fn gate_checks_drop_facts_without_memory() {
        let p = b"^abc[de]f";
        let (gate, old) = gates(&p[..], 0);
        assert!(
            gate.min_length > 0 && gate.starts.is_some() && gate.lead.len > 0,
            "{old:?}"
        );
        vm::starts::refuse_tables(true);
        let (refused, _) = gates(&p[..], 0);
        let mut co = CompileOptions::with_options(0);
        co.options = co.effective_options();
        let c = compile_full::<u8>(p, &co);
        vm::starts::refuse_tables(false);
        assert_eq!(refused.min_length, 0, "{refused:?}");
        assert!(refused.starts.is_none(), "{refused:?}");
        assert_eq!(refused.lead.len, 0, "{refused:?}");
        assert!(c.is_ok());
    }

    // A lookaround is a move past it in the automaton the checks read, so
    // a pattern with one keeps its gate.
    #[test]
    fn gate_checks_keep_lookarounds() {
        for p in [
            &b"^(?=abc)abc"[..],
            b"^abc(?!d)",
            b"^(?<=x)y",
            b"^x(?<!y)z",
            b"^(?(?=a)ab|cd)",
            b"^(?=a(?!b))ac",
            b"^(*napla:abc)abc",
            b"^(*naplb:x)y",
            b"^(*napla:a+)a",
            b"^(a)(*scan_substring:(1)a)",
            b"^(a)(*scs:(1)a)b",
        ] {
            let (gate, old) = gates(p, 0);
            assert!(gate.on, "{p:?}");
            assert!(
                same(&gate, &old),
                "{p:?}: checked {gate:?}, unchecked {old:?}"
            );
        }
    }

    // The checkers read the moves of recursion (a call to its target, a
    // return to every return site of its group): the minimum length of a
    // recursive pattern is the shortest path through them, where with no
    // such moves a path through a call reached no match. A `GroupEnd` may
    // go to a return site on its first pass too, without the call, so
    // `(a)(?1)` is bounded by 1, not 2: a lower bound, which is all the
    // gate needs.
    #[test]
    fn checkers_read_recursion_moves() {
        for (p, want) in [
            (&b"(a)(?1)"[..], 1),
            (b"(ab)(?1)c", 3),
            (b"a(?R)?b", 2),
            (b"(x(?1)?y)z", 3),
        ] {
            let mut co = CompileOptions::with_options(0);
            co.options = co.effective_options();
            let c = compile_full::<u8>(p, &co).unwrap();
            let prog = c.program.vm.as_ref().unwrap().as_program();
            assert_eq!(vm::starts::min_dist(prog), Some(want), "{p:?}");
        }
    }

    // The anchored first unit and the lead read a return too. In `(a|)(?1)b`
    // the group can end without consuming, and the `b` after the call is
    // reached only by the group's `GroupEnd` returning there: a closure
    // that left out the return sites would miss the `b`, and the checks,
    // which require every return site to be covered, would drop the fact.
    // Leaving `b` out of the first units fails both checks.
    #[test]
    fn first_unit_checkers_read_recursion_returns() {
        let bits_of = |units: &[u8]| {
            let mut bits = [0u8; 32];
            for &u in units {
                bits[usize::from(u / 8)] |= 1u8 << (u & 7);
            }
            bits
        };
        let p = b"(a|)(?1)b";
        let mut co = CompileOptions::with_options(0);
        co.options = co.effective_options();
        let c = compile_full::<u8>(p, &co).unwrap();
        let prog = c.program.vm.as_ref().unwrap().as_program();
        for (units, lead, want) in [
            (&b"ab"[..], (b'a', b'b'), true),
            (b"a", (b'a', b'a'), false),
        ] {
            assert_eq!(
                vm::starts::starts_check(prog, &bits_of(units)),
                want,
                "starts {units:?}"
            );
            assert_eq!(vm::starts::lead_check(prog, &[lead]), want, "lead {lead:?}");
        }
    }

    // The witness invariant does not cover recursion, so a pattern with it
    // gets no gate; the search's own start-of-match checks still run.
    #[test]
    fn gate_checks_leave_out_recursion() {
        for p in [&b"^a(?R)?b"[..], b"^(a)(?1)"] {
            let (gate, _) = gates(p, 0);
            assert!(!gate.on, "{p:?}");
        }
    }

    // The body walk is one pass over the program whatever the nesting: a
    // step per instruction and one per lookaround it closes, so at most
    // twice the program's length. 250 nested lookaheads around 1000
    // classes would take about 250 times that if each body were walked
    // on its own.
    #[test]
    fn gate_check_walks_nested_bodies_once() {
        for depth in [1, 250] {
            let p = format!(
                "{}{}{}",
                "(?=".repeat(depth),
                "[ab]".repeat(1000),
                ")".repeat(depth)
            );
            let mut co = CompileOptions::with_options(0);
            co.parens_nest_limit = 1000;
            co.options = co.effective_options();
            vm::starts::body_steps();
            let c = compile_full::<u8>(p.as_bytes(), &co).unwrap();
            let steps = vm::starts::body_steps();
            let len = c.program.vm.as_ref().unwrap().as_program().insts.len();
            assert!(
                len > 1000,
                "depth {depth}: program length: got = {len}, wanted = over 1000"
            );
            assert!(
                steps > 0 && steps <= 2 * len,
                "depth {depth}: steps: got = {steps}, wanted = 1 to {}",
                2 * len
            );
        }
    }

    // The body walk's stack grows only within what the allocator grants:
    // refused, the walk fails and the pattern loses its gate, and
    // compiling goes on (design 6, rule 7).
    #[test]
    fn gate_check_drops_the_gate_without_stack_memory() {
        let p = b"^(?=a)ab";
        let (gate, _) = gates(&p[..], 0);
        assert!(gate.on, "{gate:?}");
        vm::starts::refuse_stack(true);
        let (refused, _) = gates(&p[..], 0);
        vm::starts::refuse_stack(false);
        assert!(!refused.on, "{refused:?}");
    }

    /// The study's required unit and whether `req_check` confirms it over
    /// the compiled program, and whether it confirms the unit one past it.
    fn req_checked(pattern: &[u8], options: u32) -> (Option<(u8, u8)>, bool, bool) {
        let mut co = CompileOptions::with_options(options);
        co.options = co.effective_options();
        let c = compile_full::<u8>(pattern, &co).unwrap();
        let prog = c.program.vm.as_ref().unwrap().as_program();
        let req = required_bytes(c.program.start_opt.req);
        let past = req.map(|(a, b)| (a.wrapping_add(1), b.wrapping_add(1)));
        (
            req,
            req.is_some_and(|pair| vm::starts::req_check(prog, pair)),
            past.is_some_and(|pair| vm::starts::req_check(prog, pair)),
        )
    }

    // `req_check` confirms the study's required unit over the program
    // (`Linear::prove_required`), classes of the unit's two cases included,
    // and refuses the unit one past it. In UTF mode `A` reads a `Char`'s
    // or `CharCaseless`'s unit only below 128, and a repeat's run not at
    // all, so a unit of a repeated multi-unit character is not confirmed,
    // and the linear engine drops it.
    #[test]
    fn req_check_confirms_the_required_unit() {
        use crate::options::UTF;
        for (p, options, unit) in [
            (&br"^(\w+)=(\d+);"[..], 0, b';'),
            (br"a+b*c", 0, b'c'),
            (br"x(?:ab|cb)\d", 0, b'b'),
            (br"(?i)fo+z", 0, b'z'),
            (br"abc{2,}", 0, b'c'),
            (br"\d+\.\d+", 0, b'.'),
            (br"[aA]b[cC]", 0, b'c'),
            (br"x[Aa]{2,3}", 0, b'a'),
            (br"^(\w+)=(\d+);", UTF, b';'),
            ("x\u{e9}".as_bytes(), UTF, 0xa9),
            ("\u{e9}.*z".as_bytes(), UTF, b'z'),
            (br"(?i)abz", UTF, b'z'),
        ] {
            let (req, ok, past) = req_checked(p, options);
            let pair = req.unwrap();
            assert!(
                pair.0 == unit || pair.1 == unit,
                "{p:?}: required unit: got = {pair:?}, wanted = {unit:?}"
            );
            assert!(ok, "{p:?}: req_check: got = refused, wanted = confirmed");
            assert!(
                !past,
                "{p:?}: req_check one past: got = confirmed, wanted = refused"
            );
        }
        let (req, ok, _) = req_checked(br"\x{100}+", UTF);
        assert!(
            req.is_some() && !ok,
            "UTF repeat: got = {req:?} {ok}, wanted = a unit, refused"
        );
    }

    /// The units set in a start bitmap.
    fn units_of(bits: &[u8; 32]) -> Vec<u8> {
        (0..=255u8)
            .filter(|&u| bits[usize::from(u / 8)] & (1u8 << (u & 7)) != 0)
            .collect()
    }

    /// `start_bits` of a pattern's compiled program, in units.
    fn made_bits(pattern: &[u8], options: u32) -> Option<Vec<u8>> {
        made_bits_in::<u8>(pattern, options)
    }

    /// [`made_bits`] in the library of `U`, for an ASCII pattern.
    fn made_bits_in<U: CodeUnit>(pattern: &[u8], options: u32) -> Option<Vec<u8>> {
        let mut co = CompileOptions::with_options(options);
        co.options = co.effective_options();
        let units: Vec<U> = pattern
            .iter()
            .map(|&b| U::from_value(u32::from(b)).unwrap())
            .collect();
        let c = compile_full::<U>(&units, &co).unwrap();
        let prog = c.program.vm.as_ref().unwrap().as_program();
        vm::starts::start_bits(prog).map(|bits| units_of(&bits))
    }

    // `start_bits` makes the start bitmap from the program: the first units
    // of every item an attempt reaches before it consumes one, through
    // alternatives, optional items, zero-minimum repeats, lookarounds and
    // recursion's returns. It makes none where a match can consume nothing
    // first, or start with a unit no bitmap bounds, or in UTF mode.
    #[test]
    fn start_bits_from_the_program() {
        use crate::options::UTF;
        for (p, options, want) in [
            (&b"abc|def"[..], 0, Some(&b"ad"[..])),
            (b"a?b", 0, Some(b"ab")),
            (b"x*y+z", 0, Some(b"xy")),
            (b"(?i)k", 0, Some(b"Kk")),
            (b"[0-3]q", 0, Some(b"0123")),
            (b"(?=ab)a", 0, Some(b"a")),
            (b"(a|)(?1)b", 0, Some(b"ab")),
            (br"(*BSR_ANYCRLF)(?:\R|z)", 0, Some(b"\n\rz")),
            // The default BSR is Unicode's: \R also starts with VT, FF and
            // NEL (LS and PS are wider than a byte).
            (br"(?:\R|z)", 0, Some(b"\n\x0b\x0c\rz\x85")),
            (br"(a)\1", 0, Some(b"a")),
            (b"a*", 0, None),
            (b".x", 0, None),
            (br"()\1x", 0, None),
            (b"abc", UTF, None),
        ] {
            assert_eq!(
                made_bits(p, options).as_deref(),
                want,
                "{p:?}: start bitmap"
            );
        }
        // A bitmap of one unit, or two, names the first code unit; one of
        // three or none does not, and neither, for wider units, does one
        // with bit 255, which every unit above 255 tests.
        let bits_of = |units: &[u8]| {
            let mut bits = [0u8; 32];
            for &u in units {
                bits[usize::from(u / 8)] |= 1u8 << (u & 7);
            }
            bits
        };
        for (units, want8, want16) in [
            (&b"a"[..], Some((b'a', b'a')), Some((b'a', b'a'))),
            (b"Kk", Some((b'K', b'k')), Some((b'K', b'k'))),
            (b"ab", Some((b'a', b'b')), Some((b'a', b'b'))),
            (b"abc", None, None),
            (b"", None, None),
            (b"\xff", Some((0xff, 0xff)), None),
        ] {
            let bits = bits_of(units);
            assert_eq!(
                vm::starts::bits_pair::<u8>(&bits),
                want8,
                "{units:?}: 8-bit pair"
            );
            assert_eq!(
                vm::starts::bits_pair::<u16>(&bits),
                want16,
                "{units:?}: 16-bit pair"
            );
        }
        // A negated class can start with any unit but its own, 255 included.
        let negated = made_bits(b"[^a]", 0).unwrap();
        assert_eq!(negated.len(), 255, "[^a]: start units: got = {negated:?}");
        assert!(!negated.contains(&b'a'), "[^a]: got = {negated:?}");
        // In the 16-bit library a unit above 255 sets bit 255: the Kelvin
        // sign of `(*UCP)(?i)k`'s caseless set, and LS and PS of `\R`.
        for (p, want) in [
            (&b"(*UCP)(?i)k"[..], &b"Kk\xff"[..]),
            (br"(?:\R|z)", b"\n\x0b\x0c\rz\x85\xff"),
        ] {
            assert_eq!(
                made_bits_in::<u16>(p, 0).as_deref(),
                Some(want),
                "{p:?}: 16-bit start bitmap"
            );
        }
    }

    /// The `/pattern/modifiers` lines of a pcre2test input whose modifiers
    /// are `i m s x`, `utf` and `ucp`: the pattern and its compile options.
    fn corpus(file: &str) -> Vec<(Vec<u8>, u32)> {
        use crate::options::{DOTALL, EXTENDED, MULTILINE, UCP, UTF};
        let root = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../tests/upstream/testdata/"
        );
        let text = std::fs::read(format!("{root}{file}")).expect("testinput");
        let mut out = Vec::new();
        'line: for line in text.split(|&b| b == b'\n') {
            if line.len() < 3 || line[0] != b'/' {
                continue;
            }
            let Some(close) = line.iter().rposition(|&b| b == b'/') else {
                continue;
            };
            if close == 0 {
                continue;
            }
            let mut options = 0;
            for m in line[close + 1..].split(|&b| b == b',') {
                options |= match m {
                    b"utf" => UTF,
                    b"ucp" => UCP,
                    _ => {
                        let mut o = 0;
                        for &c in m {
                            o |= match c {
                                b'i' => CASELESS,
                                b'm' => MULTILINE,
                                b's' => DOTALL,
                                b'x' => EXTENDED,
                                _ => continue 'line,
                            };
                        }
                        o
                    }
                };
            }
            out.push((line[1..close].to_vec(), options));
        }
        out
    }

    /// How a fact made from the program compares with the study's.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Delta {
        Weaker,
        Same,
        Stronger,
        /// Two sets of units, neither inside the other.
        Neither,
    }

    /// A fact's units, `None` for every unit, compared: fewer units rule
    /// out more starts.
    fn set_delta(prog: Option<Vec<u32>>, study: Option<Vec<u32>>) -> Delta {
        match (prog, study) {
            (None, None) => Delta::Same,
            (Some(_), None) => Delta::Stronger,
            (None, Some(_)) => Delta::Weaker,
            (Some(p), Some(s)) if p == s => Delta::Same,
            (Some(p), Some(s)) if p.iter().all(|u| s.contains(u)) => Delta::Stronger,
            (Some(p), Some(s)) if s.iter().all(|u| p.contains(u)) => Delta::Weaker,
            _ => Delta::Neither,
        }
    }

    /// A pair's units.
    fn pair_units<U: CodeUnit>(pair: Option<(U, U)>) -> Option<Vec<u32>> {
        pair.map(|(a, b)| {
            let mut v = vec![a.value(), b.value()];
            v.sort_unstable();
            v.dedup();
            v
        })
    }

    /// The units a match can start with: the first code unit's, else the
    /// start bitmap's.
    fn start_units<U: CodeUnit>(o: &driver::StartOpt<U>) -> Option<Vec<u32>> {
        pair_units(o.first).or_else(|| {
            o.bitmap
                .map(|bits| units_of(&bits).into_iter().map(u32::from).collect())
        })
    }

    /// One row of the census: how many patterns' fact got weaker, stayed
    /// the same, got stronger or neither, and how many have it from the
    /// program and from the study.
    #[derive(Default)]
    struct Tally {
        counts: [usize; 4],
        prog: usize,
        study: usize,
        weaker: Vec<String>,
    }

    impl Tally {
        fn add(&mut self, d: Delta, prog: bool, study: bool, pattern: &[u8]) {
            self.counts[d as usize] += 1;
            self.prog += usize::from(prog);
            self.study += usize::from(study);
            if d == Delta::Weaker && self.weaker.len() < 6 {
                self.weaker
                    .push(String::from_utf8_lossy(pattern).into_owned());
            }
        }
    }

    // The census of SO1 route B' (verus/theorems/SO1.md): over the upstream
    // testinput patterns, how each fact the search uses, made from the
    // program, compares with the study's, UTF patterns apart. Run it with
    // `cargo test --release -p cg-pcre2 --lib census -- --ignored --nocapture`.
    #[test]
    #[ignore = "a census to read, not a check"]
    fn route_b_prime_census() {
        const FACTS: [&str; 6] = [
            "min length",
            "first unit",
            "bitmap",
            "start units",
            "required unit",
            "startline",
        ];
        // [utf][fact], and per UTF mode: patterns with facts from the
        // program, and with the study's.
        let mut rows: [[Tally; 6]; 2] = Default::default();
        let mut made = [[0usize; 2]; 2];
        for file in ["testinput1", "testinput2", "testinput4", "testinput5"] {
            for (p, options) in corpus(file) {
                let mut co = CompileOptions::with_options(options);
                co.options = co.effective_options();
                let Ok(c) = compile_full::<u8>(&p, &co) else {
                    continue;
                };
                let Some(vm) = c.program.vm.as_ref() else {
                    continue;
                };
                let utf = usize::from(vm.as_program().utf);
                let Some(prog) = c.program.made_opt.as_deref() else {
                    made[utf][1] += 1;
                    continue;
                };
                made[utf][0] += 1;
                let study = c.program.start_opt;
                let row = &mut rows[utf];
                let min = match prog.min_length.cmp(&study.min_length) {
                    core::cmp::Ordering::Less => Delta::Weaker,
                    core::cmp::Ordering::Equal => Delta::Same,
                    core::cmp::Ordering::Greater => Delta::Stronger,
                };
                row[0].add(min, prog.min_length > 0, study.min_length > 0, &p);
                let sets = [
                    (pair_units(prog.first), pair_units(study.first)),
                    (
                        prog.bitmap
                            .map(|b| units_of(&b).into_iter().map(u32::from).collect()),
                        study
                            .bitmap
                            .map(|b| units_of(&b).into_iter().map(u32::from).collect()),
                    ),
                    (start_units(prog), start_units(&study)),
                    (pair_units(prog.req), pair_units(study.req)),
                ];
                for (k, (a, b)) in sets.into_iter().enumerate() {
                    let (pa, sb) = (a.is_some(), b.is_some());
                    row[k + 1].add(set_delta(a, b), pa, sb, &p);
                }
                let line = match (prog.startline, study.startline) {
                    (false, true) => Delta::Weaker,
                    (true, false) => Delta::Stronger,
                    _ => Delta::Same,
                };
                row[5].add(line, prog.startline, study.startline, &p);
            }
        }
        for (utf, name) in [(0, "non-UTF"), (1, "UTF")] {
            println!(
                "{name}: {} patterns with facts from the program, {} with the study's",
                made[utf][0], made[utf][1]
            );
            println!("| fact | weaker | same | stronger | neither | has (program) | has (study) |");
            println!("|---|---:|---:|---:|---:|---:|---:|");
            for (fact, t) in FACTS.iter().zip(&rows[utf]) {
                let [w, s, st, n] = t.counts;
                println!(
                    "| {fact} | {w} | {s} | {st} | {n} | {} | {} |",
                    t.prog, t.study
                );
            }
            for (fact, t) in FACTS.iter().zip(&rows[utf]) {
                if !t.weaker.is_empty() {
                    println!("{name} {fact} weaker, e.g.: {:?}", t.weaker);
                }
            }
        }
        assert!(
            made[0][0] > 0,
            "patterns with facts from the program: got = 0"
        );
    }

    /// The made facts are made only where they skip every start the
    /// study's skip (#1069): not where `min_dist`'s minimum is below the
    /// study's (a back reference), and not where they would drop the
    /// study's start-of-line rule or required unit. A call takes them only
    /// with the default match, depth and heap limits, not matching
    /// partially.
    #[test]
    fn made_facts_dominate_and_need_default_limits() {
        let full = |p: &[u8], options: u32| {
            let mut co = CompileOptions::with_options(options);
            co.options = co.effective_options();
            compile_full::<u8>(p, &co).unwrap()
        };
        for (p, options) in [
            (&br"^(a|a)*.([bc])\2{40}"[..], 0),
            (br"\A(abc|def)=(\1){2,3}\Z", 0),
            (br"^b", crate::options::MULTILINE),
            (br"(?m)^(b)", 0),
        ] {
            let c = full(p, options);
            assert!(
                c.program.made_opt.is_none(),
                "{:?}: made facts: got = some, wanted = none",
                String::from_utf8_lossy(p)
            );
        }
        let c = full(br"(?(?<=foo)bar|cat)", 0);
        let Some(made) = c.program.made_opt.as_deref() else {
            panic!("made facts: got = none, wanted = some");
        };
        let defaults = crate::options::MatchOptions::default();
        assert!(core::ptr::eq(c.program.start_opt_for(&defaults), made));
        let (mut heap, mut matches, mut depth) = (defaults, defaults, defaults);
        heap.limits.heap_limit -= 1;
        matches.limits.match_limit -= 1;
        depth.limits.depth_limit -= 1;
        for (name, options) in [
            ("heap limit", heap),
            ("match limit", matches),
            ("depth limit", depth),
            (
                "hard partial",
                crate::options::MatchOptions::with_options(crate::options::PARTIAL_HARD),
            ),
            (
                "soft partial",
                crate::options::MatchOptions::with_options(crate::options::PARTIAL_SOFT),
            ),
        ] {
            let study = core::ptr::eq(c.program.start_opt_for(&options), &c.program.start_opt);
            assert!(study, "{name}: got = made facts, wanted = the study's");
        }
    }
}

/// DE1 item 6: the direct emit's program and lead are the IR path's on
/// every pattern of testinput1 and 2 it takes, and on a few class items
/// of each shape, with and without `PCRE2_DOTALL`; and it takes sequences
/// of its items only.
#[cfg(test)]
mod direct_tests {
    use super::{
        CompileOptions, Settings, compile, compile_direct, fast_ok, finish, front, lead_of,
        tables_of,
    };

    fn patterns() -> Vec<Vec<u8>> {
        let root = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../tests/upstream/testdata/"
        );
        let mut out = Vec::new();
        for f in ["testinput1", "testinput2"] {
            let text = std::fs::read(format!("{root}{f}")).expect("testinput");
            for line in text.split(|&b| b == b'\n') {
                if line.len() < 2 || line[0] != b'/' {
                    continue;
                }
                let Some(close) = line.iter().rposition(|&b| b == b'/') else {
                    continue;
                };
                if close > 0 && line[close + 1..].is_empty() {
                    out.push(line[1..close].to_vec());
                }
            }
        }
        // Class items of two characters, which record a shape, beside
        // longer ones.
        for p in [
            "[ab]",
            "x[a1]y",
            "[aa]",
            "[11]",
            "[k1]",
            "[ks]",
            "[Zb]",
            "[ab][cd].",
            "[aA1]",
            "[sSk]",
            "[a-z]",
            "[a-z0-9]",
            "x[A-Fa-f0-9]y",
            "[a-b]",
            "[0-9].",
            "[Z-a]",
            "[a-cx]",
            "[xa-c]",
            "[a-c][d-f]",
            "[^abc]",
            "[^ab]",
            "[^aA]",
            "x[^a-z]y",
            "[^0-9a-f]",
            "[^a-b]",
            "a[^xy]b[^z-z0]",
            // Punctuation and spaces among a class's atoms.
            "[?&]",
            "[?&]id=",
            "x[a-z_]y",
            "[A-Za-z_]+",
            "[+/]*",
            "[<>]+a",
            "[ #%]",
            "[!-/]",
            "[!-/]+[a-z]",
            "[^?&]",
            "[^<]*<",
            "[$*]",
            "[?+{}]",
            "[a_]",
            "[_a]",
            "[@`~']",
            // Case pairs, tested in place, and the ones left to the IR path.
            "[aA]",
            "[Zz]",
            "x[bB]y",
            "[aA]*",
            "[aA]+a",
            "[aA]*[^a]",
            "[aA]?[bB]",
            "[aA][bB]",
            "[ab][aA]",
            "[kK]",
            "[iI]",
            "[aAa]",
        ] {
            out.push(p.as_bytes().to_vec());
        }
        // Repeated items, of each greed, before what lets them be
        // possessive and what does not.
        for p in [
            "a*",
            "a+",
            "a?",
            "a*b",
            "a*a",
            "a+b+",
            "a?b?c",
            "ab*c+d?",
            "a*?b",
            "a+?a",
            "a??",
            "a*+",
            "a++b",
            "a?+a",
            "[ab]*c",
            "[ab]+[bc]",
            "[ab]*[cd]*e",
            "[^a]*a",
            "[^a]*b",
            "[a-c]?[c-e]",
            "x*y*z*",
            "x*y*x",
            "x?y?x",
            ".*",
            ".*a",
            "a.*",
            ".+?",
            "a.*?b",
            "[0-9]+.",
            "a*[^a]",
            "[ab]*?x",
            "a+[a1]",
            "k*K",
            "a?b+c*",
        ] {
            out.push(p.as_bytes().to_vec());
        }
        // Literals that a caseless compile matches either way: letters,
        // which have another case (K and S among them, whose Unicode
        // caseless sets are not consulted outside UCP), and other
        // characters, which do not.
        for p in [
            "aB1c", "Kk", "xs", "a*A", "a*B", "1*1", "1*2", "a+b", "a*1", "1*a", "xYz", "s.s",
            "AbC*d", "1+x", "k?K", "a*b*A", "a*?A", "a.*A", "Ab1?2", "ab12cd",
        ] {
            out.push(p.as_bytes().to_vec());
        }
        // Runs about the lead's 32 positions: one that fills it, ones
        // past it, one that fills it after a repeat or a class, and runs
        // after a full lead. In the last two, caseless (under `CASELESS`
        // or after `(?i)`), the 32 letters fill the lead one at a time
        // and the digits' run then starts on a full lead.
        for p in [
            "abcdefghijklmnopqrstuvwxyz012345",
            "abcdefghijklmnopqrstuvwxyz0123456",
            "helloworld10000foobarbazhelloworld10000foobarbaz",
            "abcdefghijklmnopqrstuvwxyz01234[ab]cdefgh",
            "abcdefghijklmnopqrstuvwxyz0123[ab]cdefgh",
            "x*abcdefghijklmnopqrstuvwxyz0123456789",
            "abcdefghijklmnopqrstuvwxyz0123456789Kk.ab",
            "abcdefghijklmnopqrstuvwxyzabcdef0123",
            "(?i)abcdefghijklmnopqrstuvwxyzabcdef0123",
        ] {
            out.push(p.as_bytes().to_vec());
        }
        // Sequences after the option setting `(?i)`, which makes them
        // caseless as `CASELESS` does.
        for p in [
            "(?i)",
            "(?i)a",
            "(?i)aB1c",
            "(?i)Kk",
            "(?i)a*",
            "(?i)a*b",
            "(?i)a*A",
            "(?i)1*",
            "(?i)1*a",
            "(?i)x.y",
            "(?i)ab*c+d?",
            "(?i)k?K",
            "(?i)a+?b",
            "(?i).*a",
            "(?i)[ab]",
            "(?i)(?i)a",
            "(?is)a",
            "a(?i)b",
        ] {
            out.push(p.as_bytes().to_vec());
        }
        out
    }

    #[test]
    fn direct_emit_equals_the_ir_path() {
        let mut taken = 0;
        let mut dots = 0;
        let mut classes = 0;
        let mut repeats = 0;
        let mut possessed = 0;
        let mut caseless = 0;
        let mut in_place = 0;
        let mut prefixed = 0;
        let mut literal = 0;
        for variant in 0..16 {
            let dotall = variant & 1 != 0;
            let mut options = CompileOptions::default();
            if dotall {
                options.options |= crate::options::DOTALL;
            }
            if variant & 2 != 0 {
                options.options |= crate::options::UNGREEDY;
            }
            if variant & 4 != 0 {
                options.options |= crate::options::NO_AUTO_POSSESS;
            }
            let ci = variant & 8 != 0;
            if ci {
                options.options |= crate::options::CASELESS;
            }
            for p in patterns() {
                let Some((d, dl, _)) =
                    crate::direct::compile::<u8>(&p, &options, tables_of(&options))
                else {
                    continue;
                };
                taken += 1;
                if p.iter().all(|&u| u.is_ascii_alphanumeric()) {
                    literal += 1;
                }
                if p.starts_with(b"(?i)") {
                    prefixed += 1;
                }
                if ci
                    && d.insts
                        .iter()
                        .any(|i| matches!(i, crate::vm::Inst::CharCaseless(..)))
                {
                    caseless += 1;
                }
                if p.contains(&b'.') {
                    dots += 1;
                }
                if d.classes
                    .iter()
                    .any(|c| c.in_place == crate::vm::InPlace::Always)
                {
                    in_place += 1;
                }
                if p.contains(&b'[') {
                    classes += 1;
                }
                if d.insts
                    .iter()
                    .any(|i| matches!(i, crate::vm::Inst::RepeatOne { .. }))
                {
                    repeats += 1;
                }
                if d.insts.iter().any(|i| {
                    matches!(
                        i,
                        crate::vm::Inst::RepeatOne {
                            mode: crate::vm::RepeatMode::Possessive,
                            ..
                        }
                    )
                }) && !p.contains(&b'+')
                {
                    possessed += 1;
                }
                let f = front::<u8>(&p, &options).expect("front");
                let settings = Settings {
                    tables: tables_of(&options),
                    recursion_guard: None,
                    ordered: false,
                };
                let want = compile::compile::<u8>(&f.ir, &settings).expect("compile");
                assert!(
                    d == want,
                    "{} (dotall {dotall}): program: got = the direct emit's, wanted = the IR path's",
                    String::from_utf8_lossy(&p)
                );
                assert!(
                    dl == lead_of(&f.ir),
                    "{} (dotall {dotall}, caseless {ci}): lead: got = the direct emit's, wanted = the IR path's",
                    String::from_utf8_lossy(&p)
                );
                assert!(
                    dl == crate::direct::lead_under::<u8>(&p, options.options),
                    "{} (dotall {dotall}, caseless {ci}): lead: got = the one taken in the loop, wanted = a second reading's",
                    String::from_utf8_lossy(&p)
                );
            }
        }
        assert!(
            caseless >= 100,
            "coverage: got = {caseless} taken with a caseless character, wanted = at least 100"
        );
        assert!(
            in_place >= 8,
            "coverage: got = {in_place} taken with a class tested in place, wanted = at least 8"
        );
        assert!(
            prefixed >= 200,
            "coverage: got = {prefixed} taken after a (?i), wanted = at least 200"
        );
        assert!(
            literal >= 100,
            "coverage: got = {literal} taken as a literal run, wanted = at least 100"
        );
        assert!(
            taken >= 20,
            "coverage: got = {taken} taken, wanted = at least 20"
        );
        assert!(
            dots >= 4,
            "coverage: got = {dots} taken with a dot, wanted = at least 4"
        );
        assert!(
            classes >= 2,
            "coverage: got = {classes} taken with a class, wanted = at least 2"
        );
        assert!(
            repeats >= 40,
            "coverage: got = {repeats} taken with a repeat, wanted = at least 40"
        );
        assert!(
            possessed >= 10,
            "coverage: got = {possessed} made possessive, wanted = at least 10"
        );
    }

    /// The facts the direct emit's compile reports, its start bitmap
    /// included, are the IR path's fast-tier compile's.
    #[test]
    fn direct_emit_info_is_the_ir_paths() {
        let options = CompileOptions::default();
        let mut taken = 0;
        for p in patterns()
            .into_iter()
            .chain(grouped())
            .chain(captured())
            .chain(escaped())
            .chain(digits())
            .chain(optional())
            .chain(negated())
        {
            let Some(Ok(d)) = compile_direct::<u8>(&p, &options) else {
                continue;
            };
            taken += 1;
            let f = front::<u8>(&p, &options).expect("front");
            let fast = fast_ok::<u8>(&f.ir, &options);
            let want = finish(&p, f, &options, fast, true, false).expect("finish");
            assert!(
                fast,
                "{}: tier: got = full, wanted = fast",
                String::from_utf8_lossy(&p)
            );
            assert_eq!(d.info, want.info, "{}: info", String::from_utf8_lossy(&p));
        }
        assert!(
            taken >= 10,
            "coverage: got = {taken} taken, wanted = at least 10"
        );
    }

    /// The direct emit's start bitmap is the IR path's, shape by shape
    /// (verus/theorems/DE1.md, item 13): each row a pattern the direct
    /// emit takes, the options added, and the characters its bitmap
    /// holds; none where the study makes a first code unit, gives up, or
    /// finds every piece can be skipped.
    #[test]
    fn direct_emit_start_bitmap_rows() {
        use crate::options::{CASELESS, NO_START_OPTIMIZE};
        let rows: &[(&str, u32, Option<&str>)] = &[
            ("[a-c]+", 0, Some("abc")),
            // `^` first: every character but the rest.
            ("[^b-y]", 0, Some("^bcdefghijklmnopqrstuvwxy")),
            (".x", 0, None),
            ("a*b", 0, Some("ab")),
            ("a+b", 0, None),
            ("a?[xy]", 0, Some("axy")),
            ("[ab]*c", 0, Some("abc")),
            ("[ab]?.", 0, None),
            ("x*", 0, None),
            ("(?i)a*b", 0, Some("aAbB")),
            ("a*b", CASELESS, Some("aAbB")),
            ("a", CASELESS, None),
            // A character after pieces that can be skipped: it stops the
            // scan, its run's first character.
            ("a*bcd", 0, Some("ab")),
            ("[xy]?z9", 0, Some("xyz")),
            // A caseless letter first, written alone: a first code unit.
            ("(?i)ab*", 0, None),
            ("a*b?", 0, None),
            ("[aA]x", 0, None),
            ("x?[aA]", 0, Some("xaA")),
            ("a*b", NO_START_OPTIMIZE, None),
        ];
        for &(p, extra, want) in rows {
            let mut options = CompileOptions::default();
            options.options |= extra;
            let Some(Ok(d)) = compile_direct::<u8>(p.as_bytes(), &options) else {
                panic!("{p}: direct emit: got = declined, wanted = taken");
            };
            let f = front::<u8>(p.as_bytes(), &options).expect("front");
            let fast = fast_ok::<u8>(&f.ir, &options);
            let ir = finish(p.as_bytes(), f, &options, fast, true, false).expect("finish");
            assert_eq!(
                d.info.first_bitmap, ir.info.first_bitmap,
                "{p}: bitmap: got = direct emit's, wanted = IR path's"
            );
            let got = d.info.first_bitmap.map(|m| {
                (0u8..=255)
                    .filter(|&c| m[usize::from(c >> 3)] & (1 << (c & 7)) != 0)
                    .collect::<Vec<u8>>()
            });
            let wanted = want.map(|s| match s.strip_prefix('^') {
                Some(out) => (0u8..=255)
                    .filter(|c| !out.as_bytes().contains(c))
                    .collect(),
                None => {
                    let mut w = s.as_bytes().to_vec();
                    w.sort_unstable();
                    w
                }
            });
            assert_eq!(got, wanted, "{p}: bitmap characters");
        }
    }

    /// Patterns with unnamed, unrepeated capturing groups among
    /// alternatives and non-capturing groups: alone, side by side, nested,
    /// in alternatives, with repeats inside and around them.
    fn captured() -> Vec<Vec<u8>> {
        [
            "(a)",
            "(ab)",
            "(a|b)",
            "(a)(b)",
            "((a)b)",
            "(a(b)c)",
            "(?:(a)|b)",
            "((a)|(b))",
            "x(y|z)w",
            "(a*)b",
            "a*(b|c)",
            "(a|b|c)d",
            "a(b(c(d)))",
            "(a)|b",
            "a|(b)",
            "(.)",
            "([ab])c",
            "(a+)(b?)",
            "(?:a)(b)",
            "(a|(?:b|(c)))d*",
            "k*(K|k)",
            "(ab|ac)d",
            "ab(cd)ef(g|h)",
            "(x*)(y*)x",
        ]
        .iter()
        .map(|p| p.as_bytes().to_vec())
        .collect()
    }

    /// Patterns of alternatives and groups with `\d`: alone, repeated by
    /// each quantifier and greed (its repeat possessive or not by what
    /// follows: a digit, a class, a `.`, another `\d`), beside `[0-9]`,
    /// in groups and alternatives, and the find benchmark shape without
    /// its optional group.
    fn digits() -> Vec<Vec<u8>> {
        [
            "(\\d+)",
            "\\d(a)",
            "\\d+x|y",
            "\\d+1|y",
            "a\\d*?(b)",
            "(\\d)\\d",
            "[0-9]\\d+(a)",
            "\\d+[0-9](a)",
            "\\d+[a-z](a)",
            "\\d+[^5x](a)",
            "\\d+.|a",
            "\\d*\\d(a)",
            "\\d+?a|b",
            "\\d++(a)",
            "\\d?\\d|x",
            "(?:\\d|x)",
            "(?:a|\\d)b*?(c)",
            "x\\d?|\\d",
            "(\\d+)-(\\d+)|z",
            "a\\d+b|c",
            "\\.\\d(x)",
            "\\d\\d(?:a|\\d)",
            "\\d+(?:x|\\d)",
            "\\d+(?:x|y)",
            "(?:item|entry)-7-(\\d+)(?:-[a-z]+)",
            "(?:item|entry)-123-(\\d+)(?:-[a-z]+)",
        ]
        .into_iter()
        .map(|p| p.as_bytes().to_vec())
        .collect()
    }

    /// Patterns with a negated class of one character, `[^c]` (upstream's
    /// `OP_NOT`), as libselinux's file_contexts and Suricata's rules write
    /// them: first, after a literal, repeated each way, in groups and
    /// beside what makes a repeat possessive.
    fn negated() -> Vec<Vec<u8>> {
        [
            "^/usr/bin/tpm2_[^/]+$",
            "^/usr/bin/umount(\\.[^/]+)?$",
            "^/etc/ld-musl-[^/]*\\.path$",
            "^/usr/lib/xen-[^/]*/bin/xl$",
            "^/usr/lib/nvidia-graphics(-[^/]*/)?libXvMCNVIDIA\\.so.*$",
            "^/run/(i)?ppp.*pid[^/]*$",
            "^/usr/lib/systemd/system/[^/]*sleep.*$",
            "^/var/lib/amanda/[^/]+(/.*)?$",
            "^/usr/share/apr(-[0-9])?/build/[^/]+\\.sh$",
            "<title>Index of \\/[^<]*<\\/title>",
            "[^a]",
            "[^a]b",
            "a[^a]",
            "[^a]*",
            "[^a]+a",
            "[^a]*a",
            "[^a]*b",
            "[^a]?a",
            "[^a]*?a",
            "[^a]++a",
            "[^/]*[^/]",
            "[^/]*[^a]",
            "[^a]*[ab]",
            "[^a]*[bc]",
            "[^a]*[^bc]",
            "[bc]*[^a]",
            "[^0]*\\d",
            "\\d*[^0]",
            "[^a]*$",
            "[^a]*(?:a|b)",
            "[^a]*(?:b|c)",
            "(?:[^a]|b)*c",
            "(?:a|[^b])c",
            "x(?:[^a]|b)",
            "([^/]*)x",
            "([^/])?x",
            "^[^/]",
            "^(?:[^/]|a)",
            "[^\\x22]",
            "[^]]",
            "[^-]",
            "[^^]",
            "[^ ]",
            "(?:[^aa])",
            "(?:[^aa]|b)c",
        ]
        .iter()
        .map(|p| p.as_bytes().to_vec())
        .collect()
    }

    /// Patterns of alternatives and groups with an optional group,
    /// `(?:...)?` or `(...)?`: alone, at the start, middle and end, with
    /// alternatives, nested, side by side, beside capturing groups and
    /// `\d`, repeats before it whose possessiveness reads past it (or
    /// into it), repeats inside it, a body that may match nothing, and the
    /// find benchmark shape.
    fn optional() -> Vec<Vec<u8>> {
        [
            "(?:item|entry)-7-(\\d+)(?:-[a-z]+)?",
            "(?:item|entry)-123-(\\d+)(?:-[a-z]+)?",
            "a(?:bc)?d",
            "a(?:b|c)?d",
            "(a)(?:-[a-z]+)?",
            "(a)(?:-b)?",
            "x*(?:y)?x",
            "x*(?:x)?y",
            "x*(?:y)?z",
            "x*(?:y|x)?z",
            "x*(?:y|z)?w",
            "x+(?:y)?",
            "x*?(?:y)?x",
            "(?:ab)?c",
            "(?:ab|c)?d",
            "(?:a(?:b)?c)?d",
            "(?:a*)?b",
            "(?:a)?(?:b)?c",
            "(?:ab)?",
            "(?:a)?",
            "\\d(?:\\d)?",
            "(?:\\d+|x)?y",
            "a|(?:b)?c",
            "(?:a|b)?|c",
            "((?:a)?b)",
            "(?:(a)|b)?c",
            "(?:a(b)c)?d",
            "[ab]*(?:a)?c",
            "[ab]*(?:c)?d",
            "(?:x)?y*z",
            "(?:.)?a",
            "a(?:b)?(?:c)?(?:d)?e",
            "a(?#c)(?:b)?c",
            "a(?:\\*)?b",
            // Optional capturing groups (DE1 item 27), libselinux's
            // file_contexts shapes among them.
            "(a)?b",
            "a(bc)?d",
            "(a|b)?c",
            "(a|b|c)?d",
            "x*(y)?x",
            "x*(x)?y",
            "x*(y|x)?z",
            "(a(b)?c)?d",
            "((a)?b)?c",
            "((?:a|b)?c)?d",
            "(a)?(b)?c",
            "(a)?",
            "(a*)?b",
            "(.)?a",
            "(\\d+|x)?y",
            "\\d(\\d)?",
            "a|(b)?c",
            "(a|b)?|c",
            "x(a|(b)?c)?y",
            "(?:(a)?|b)c",
            "((a|b)?c|d)?e",
            "^/xen(/.*)?$",
            "^/var/account(/.*)?$",
            "^/usr/(local/)?lib(64)?/wine/.+\\.so$",
            "^/usr/(.*/)?man/.*$",
            "^/usr/lib(/.*)?/nvidia/.+\\.so(\\..*)?$",
        ]
        .into_iter()
        .map(|p| p.as_bytes().to_vec())
        .collect()
    }

    /// Patterns of alternatives and groups with escaped characters and
    /// comments: every metacharacter escaped, other punctuation escaped,
    /// escapes repeated and in literal runs, and comments before, between
    /// and after elements.
    fn escaped() -> Vec<Vec<u8>> {
        [
            "\\*\\*(.+?)\\*\\*(?#7)",
            "\\*\\*(.+?)\\*\\*(?#123)",
            "(?#c)a(b)",
            "a(?#c)b(c)",
            "\\.(a)|\\$",
            "(\\(|\\))+?x|y",
            "\\*+(a)",
            "\\?*(b)\\+",
            "\\[a\\](x)",
            "\\{(\\})",
            "(?#a)(?#b)(x)|(?#)y",
            "x\\\\(y)",
            "(\\^)\\|",
            "a\\-b|c",
            "\\/(\\#)\\ ",
            "(?:\\~|\\!)\\@",
            "\\\"(\\%)\\&",
            "\\.\\.(.)\\.",
            "\\**(a)",
            "\\.*?|b",
            "\\\\+(?:\\\\)",
            "a(b)(?#x)",
            "(a(?#x)|b)",
            "(?:a(?#x)|(?#y)b)c",
            "a*(?#x)b|c",
            "(?#x y-z_0)(a)",
            "(?#)(?:a|b)",
            "\\a(b)",
            "\\Ba|c",
            "\\x41(a)",
            "a\\Q*\\E|b",
            "(a)\\",
            "(?#a.b)(c)",
            "(?#(c)",
            "(?#x",
            "a(?#x)*|b",
            "a*(?#x)?|b",
            "a(?#x)+b|c",
            "\\*a",
            "a\\*",
            "\\k<n>|a",
            "\\1(a)",
            "\\0|a",
            "\\(?:a|b)",
            "[\\*](a)",
            // Hex escapes of a character a `\` makes itself, and the ones
            // left to the IR path (a letter's or a digit's, one digit,
            // braces).
            "\\x3b(a)",
            "a\\x22b|c",
            "(?:\\x3B)+",
            "\\x2a+\\x2A*?(x)",
            "\\x7f(a)|\\x20",
            "\\x5c\\x5c(a)",
            "\\x3bc(a)",
            "\\x3bc|d",
            "\\x22[a-z]+\\x22",
            "\\x30(a)",
            "\\x61(a)",
            "\\x3(a)",
            "\\x{3b}(a)",
            "\\x3g(a)",
            "\\x1f(a)",
            "\\xff(a)",
            "\\x(a)",
            "You have an error in your SQL syntax\\x3b check the manual that corresponds to your (?:MySQL|MariaDB) server version",
            "^Mozilla\\/4\\.0 \\(compatible\\x3b MSIE [56]\\.\\d+\\x3b Windows NT 5\\.[01]",
        ]
        .iter()
        .map(|p| p.as_bytes().to_vec())
        .collect()
    }

    /// The grouped emit takes `\xHH` of a character a `\` makes itself,
    /// as Suricata writes `;` and `"`, and leaves every other hex escape
    /// to the IR path (DE1 item 25).
    #[test]
    fn grouped_emit_takes_hex_escapes_of_escaped_characters() {
        let options = CompileOptions::default();
        for (p, takes) in [
            ("\\x3b(a)", true),
            ("a\\x22b|c", true),
            ("\\x7F|\\x20", true),
            ("\\x5c(a)", true),
            ("\\x3bc|d", true),
            (
                "You have an error\\x3b check (?:MySQL|MariaDB) server",
                true,
            ),
            ("\\x30(a)", false),
            ("\\x61(a)", false),
            ("\\x41(a)", false),
            ("\\x1f(a)", false),
            ("\\xff(a)", false),
            ("\\x3(a)", false),
            ("\\x3g(a)", false),
            ("\\x{3b}(a)", false),
            ("\\x(a)", false),
        ] {
            let got =
                crate::direct::grp::compile::<u8>(p.as_bytes(), &options, tables_of(&options))
                    .is_some();
            assert_eq!(got, takes, "{p}: taken: got = {got}, wanted = {takes}");
        }
    }

    /// The grouped emit takes an optional capturing group, `(...)?`, as
    /// libselinux's file_contexts patterns write `(/.*)?`, and leaves to
    /// the IR path the forms it does not take: a lazy or possessive `?`,
    /// `UNGREEDY`, `NO_AUTO_CAPTURE` and a repeated group (DE1 item 27).
    #[test]
    fn grouped_emit_takes_optional_capturing_groups() {
        let plain = CompileOptions::default();
        let dotall = CompileOptions {
            options: crate::options::DOTALL,
            ..CompileOptions::default()
        };
        let ungreedy = CompileOptions {
            options: crate::options::UNGREEDY,
            ..CompileOptions::default()
        };
        let nac = CompileOptions {
            options: crate::options::NO_AUTO_CAPTURE,
            ..CompileOptions::default()
        };
        for (p, o, takes) in [
            ("(a)?b", &plain, true),
            ("(a|b)?c", &plain, true),
            ("x(a|(b)?c)?y", &plain, true),
            ("^/xen(/.*)?$", &dotall, true),
            ("^/usr/(local/)?lib(64)?/wine/.+\\.so$", &dotall, true),
            ("(a)??b", &plain, false),
            ("(a)?+b", &plain, false),
            ("(a)*b", &plain, false),
            ("(a)?b", &ungreedy, false),
            ("(a)?b", &nac, false),
        ] {
            let got = crate::direct::grp::compile::<u8>(p.as_bytes(), o, tables_of(o)).is_some();
            assert_eq!(got, takes, "{p}: taken: got = {got}, wanted = {takes}");
        }
    }

    /// The grouped emit takes a negated class of one character, `[^c]`
    /// (upstream's `OP_NOT`), as libselinux's file_contexts write `[^/]`,
    /// and leaves to the IR path what it does not take: one under
    /// `CASELESS`, a class of one character that is no class character,
    /// and a negated class of one character written as more, `[^aa]`
    /// (DE1 item 28). The sequence emitter declines them all.
    #[test]
    fn grouped_emit_takes_negated_one_character_classes() {
        let plain = CompileOptions::default();
        let dotall = CompileOptions {
            options: crate::options::DOTALL,
            ..CompileOptions::default()
        };
        let caseless = CompileOptions {
            options: crate::options::CASELESS,
            ..CompileOptions::default()
        };
        for (p, o, takes) in [
            ("^/usr/bin/tpm2_[^/]+$", &dotall, true),
            ("^/usr/bin/umount(\\.[^/]+)?$", &dotall, true),
            ("^/var/lib/amanda/[^/]+(/.*)?$", &dotall, true),
            ("<title>Index of \\/[^<]*<\\/title>", &plain, true),
            ("(?:[^a]|b)c", &plain, true),
            ("([^/]*)x", &plain, true),
            ("[^a]b", &plain, false),
            ("(?:[^a]|b)c", &caseless, false),
            ("(?:[^\\x22]|b)c", &plain, false),
            ("(?:[^]]|b)c", &plain, false),
            ("(?:[^-]|b)c", &plain, false),
            ("(?:[^ ]|b)c", &plain, false),
            ("[^aa]b", &plain, false),
            ("(?:[^aa]|b)c", &plain, false),
        ] {
            let got = crate::direct::grp::compile::<u8>(p.as_bytes(), o, tables_of(o)).is_some();
            assert_eq!(got, takes, "{p}: taken: got = {got}, wanted = {takes}");
            assert!(
                crate::direct::compile::<u8>(p.as_bytes(), o, tables_of(o)).is_none(),
                "{p}: taken by the sequence emitter, wanted = declined"
            );
        }
    }

    /// The grouped emit takes a pattern of `GSEQ_MAX - 2` elements, whose
    /// program is the IR path's, and declines one of `GSEQ_MAX - 1`: at
    /// three instructions an element its code stays below `CODE_MAX` (DE1
    /// item 27). The declined pattern compiles on the IR path.
    #[test]
    fn grouped_emit_takes_patterns_below_the_element_bound() {
        let options = CompileOptions::default();
        let with = |elements: usize| {
            // `(a|b)` is five elements, each `c` one more.
            let mut p = b"(a|b)".to_vec();
            p.extend(std::iter::repeat_n(b'c', elements - 5));
            p
        };
        let max = crate::compile::subset::GSEQ_MAX;
        let p = with(max - 2);
        let got = crate::direct::grp::compile::<u8>(&p, &options, tables_of(&options));
        let Some((d, _, _)) = got else {
            panic!("{} elements: declined, wanted = taken", max - 2);
        };
        let f = front::<u8>(&p, &options).expect("front");
        let settings = Settings {
            tables: tables_of(&options),
            recursion_guard: None,
            ordered: false,
        };
        let want = compile::compile::<u8>(&f.ir, &settings).expect("compile");
        assert!(
            d == want,
            "{} elements: program: got = the grouped emit's, wanted = the IR path's",
            max - 2
        );
        let p = with(max - 1);
        assert!(
            crate::direct::grp::compile::<u8>(&p, &options, tables_of(&options)).is_none(),
            "{} elements: taken, wanted = declined",
            max - 1
        );
        assert!(
            compile::<u8>(&p, &options).is_ok(),
            "{} elements: the IR path's compile",
            max - 1
        );
    }

    /// Patterns of alternatives and non-capturing groups: nested groups,
    /// repeats inside and around them, and what they let be possessive.
    fn grouped() -> Vec<Vec<u8>> {
        [
            // Punctuation classes in grouped patterns, `$` and `{` among
            // them (which the early-decline scan passes over in a class).
            "(?:[?&]|x)",
            "[?&]id=[0-9]*(?:'|%27)",
            "([{]a|a)b",
            "(a|[$x])c",
            "(a)[$x]",
            "[{}x](a)",
            "(?:[$x]|b)c",
            "O:[0-9]+:\\\"[A-Za-z_]+(?:a|b)",
            "O:\\d+:\\x22[A-Za-z_]+\\x22:\\d+:\\{",
            "[?&]id=[0-9]*(?:'|%27|\\x22|%22)",
            "a|b",
            "ab|cd",
            "abc|d|ef",
            "(?:a|b)",
            "(?:ab)",
            "(?:ab)c",
            "x(?:ab|cd)y",
            "(?:a|b)c",
            "ab(?:c|d)",
            "a(?:b(?:c|d)|e)f",
            "(?:(?:a|b)|c)",
            "(?:(?:(?:a)))",
            "(?:a*|b)c",
            "a*(?:b|c)",
            "a*(?:a|b)",
            "a+(?:b|c)d",
            "a?(?:b|c?)d",
            "[ab]*(?:c|d)",
            "[ab]*(?:a|d)",
            ".*(?:a|b)",
            "(?:a|b).*",
            "a*|b*",
            "a*?|b+?",
            "a*+(?:b|c)",
            "x*(?:y|z)x",
            "x*(?:y*|z*)x",
            "x*(?:y*|z*)",
            "x*(?:y*|z*)(?:w|x)",
            "(?:a|b)*",
            "(?:a)+",
            "(?:)",
            "a||b",
            "(?:a|)",
            "|a",
            "a|",
            "(?:a",
            "a)",
            "(a|b)",
            "(?:[^a]|b)*c",
            "(?:[a-c]x|[d-f]y)z*",
            "k*(?:K|k)",
            "a.(?:b|.)c",
            "ab|ab|ab",
            "(?:ab|ac)d",
            "abc(?:d)",
            "ab(?:cd)ef(?:g|h)",
        ]
        .iter()
        .map(|p| p.as_bytes().to_vec())
        .collect()
    }

    /// The direct emit reads only sequences: a group, an alternative, an
    /// escape, `\d`, a comment or an anchor declines the pattern where the
    /// loop reads it, wherever it stands.
    /// Patterns of alternatives and groups made at random from a small
    /// grammar: alternatives of pieces and groups (capturing or not,
    /// optional or not), nested up to ten deep, with escapes, `\d`,
    /// classes and comments; and a few written wrong (an empty
    /// alternative, a group repeated, a `)` too many).
    // Indices drawn below a list's length, so `as usize` keeps them.
    #[allow(clippy::cast_possible_truncation)]
    fn generated_groups(count: usize) -> Vec<Vec<u8>> {
        struct Gen(u64);
        impl Gen {
            fn next(&mut self, n: u64) -> u64 {
                self.0 ^= self.0 << 13;
                self.0 ^= self.0 >> 7;
                self.0 ^= self.0 << 17;
                self.0 % n
            }
            fn alt(&mut self, out: &mut String, depth: u32, deep: u32) {
                let n = 1 + self.next(3);
                for k in 0..n {
                    if k > 0 {
                        out.push('|');
                    }
                    self.seq(out, depth, deep);
                }
            }
            fn seq(&mut self, out: &mut String, depth: u32, deep: u32) {
                for _ in 0..1 + self.next(4) {
                    if depth < deep && self.next(3) == 0 {
                        out.push_str(["(?:", "(", "(?:"][self.next(3) as usize]);
                        self.alt(out, depth + 1, deep);
                        out.push_str([")", ")?", ")", ")+", ")*", ")?"][self.next(6) as usize]);
                    } else {
                        let atoms = [
                            "a", "b", "c", "k", "K", "x", "1", "-", ".", "[ab]", "[^a]", "[a-c]",
                            "[kK]", "\\d", "\\*", "\\.", "\\[", "\\\\", "(?#c)", "(?#)",
                        ];
                        out.push_str(atoms[self.next(atoms.len() as u64) as usize]);
                        if self.next(2) == 0 {
                            let qs = ["*", "+", "?", "*?", "+?", "??", "*+", "++", "?+"];
                            out.push_str(qs[self.next(qs.len() as u64) as usize]);
                        }
                    }
                }
            }
        }
        let mut g = Gen(0x2545_f491_4f6c_dd1d);
        let mut out = Vec::with_capacity(count);
        for k in 0..count {
            let mut p = String::new();
            if k % 8 == 0 {
                // A chain of groups one inside another, 1 to 10 deep, so
                // some nest past the depth decline.
                let n = 1 + g.next(10);
                for _ in 0..n {
                    p.push_str(["(?:", "(", "(?:x|"][g.next(3) as usize]);
                }
                g.seq(&mut p, 3, 3);
                for _ in 0..n {
                    p.push_str([")", ")?", "|y)"][g.next(3) as usize]);
                }
                out.push(p.into_bytes());
                continue;
            }
            g.alt(&mut p, 0, 3);
            match g.next(40) {
                0 => p.push('|'),
                1 => p.insert_str(0, "()"),
                2 => p.push(')'),
                3 => p.push_str("\\d"),
                _ => {}
            }
            out.push(p.into_bytes());
        }
        out
    }

    /// How deep the groups of `p` nest: its `(`s that open a group, past
    /// escapes and comments.
    fn nesting(p: &[u8]) -> usize {
        let (mut d, mut most, mut i) = (0usize, 0usize, 0);
        while i < p.len() {
            match p[i] {
                b'\\' => i += 1,
                b'(' if p[i + 1..].starts_with(b"?#") => {
                    while i < p.len() && p[i] != b')' {
                        i += 1;
                    }
                }
                b'(' => {
                    d += 1;
                    most = most.max(d);
                }
                b')' => d = d.saturating_sub(1),
                _ => {}
            }
            i += 1;
        }
        most
    }

    /// The parts a grouped direct emit shares whatever its layout
    /// (`direct::grp_common`), run over a pattern as an emitter would run
    /// them, give the IR path's answers for every pattern they take: each
    /// repeat's mode (the program's `RepeatOne`s, in order), the start
    /// bitmap, the lead, and the count of repeats; and the pattern taken
    /// is written within the subset's cases, nests at most
    /// `GROUP_DEPTH_MAX` deep and is within the call budget. Over
    /// testinput1 and 2, the grouped lists and generated patterns, under
    /// each mix of the options that change these.
    /// What [`common_checked`] found of a pattern the common parts take:
    /// their answers, whether its program captures, and whether it has a
    /// start bitmap (outside UCP).
    struct Checked {
        probe: crate::direct::grp_common::Probe,
        captures: bool,
        bitmap: bool,
    }

    /// The common parts (`direct::grp_common::probe`) over `p` under
    /// `options`: `None` where they decline, else their answers checked
    /// against the IR path's (each repeat's mode, the lead, the repeats
    /// and, outside UCP, the start bitmap) and the pattern taken within
    /// the subset's cases, nesting and call budget.
    fn common_checked(p: &[u8], options: &CompileOptions, variant: u32) -> Option<Checked> {
        use crate::options::{CASELESS, UCP};
        let name = String::from_utf8_lossy(p);
        let got = crate::direct::grp_common::probe(p, options)?;
        let caseless = options.options & CASELESS != 0;
        let ucp = options.options & UCP != 0;
        assert!(
            nesting(p) <= crate::direct::grp_common::GROUP_DEPTH_MAX,
            "{name} ({variant:#x}): nesting: got = {}, wanted = at most {}",
            nesting(p),
            crate::direct::grp_common::GROUP_DEPTH_MAX
        );
        assert!(
            !caseless || !p.contains(&b'['),
            "{name} ({variant:#x}): a [ taken under CASELESS"
        );
        assert!(
            !(caseless || ucp) || !p.windows(2).any(|w| w == b"\\d"),
            "{name} ({variant:#x}): a \\d taken under CASELESS or UCP"
        );
        assert!(
            got.repeats == 0 || 4 * (2 * got.elements + 1) * got.repeats < 1000,
            "{name} ({variant:#x}): budget: got = {} elements and {} repeats",
            got.elements,
            got.repeats
        );
        let f = front::<u8>(p, options).unwrap_or_else(|e| {
            panic!("{name} ({variant:#x}): front: got = {e:?}, wanted = an IR")
        });
        let nodes =
            f.ir.nodes
                .iter()
                .filter(|n| matches!(n.kind, cg_pcre2_syntax::ir::NodeKind::Repeat(..)))
                .count();
        assert_eq!(got.repeats, nodes, "{name} ({variant:#x}): repeats");
        let settings = Settings {
            tables: tables_of(options),
            recursion_guard: None,
            ordered: false,
        };
        let prog = compile::compile::<u8>(&f.ir, &settings).expect("compile");
        let want: Vec<crate::vm::RepeatMode> = prog
            .insts
            .iter()
            .filter_map(|i| match i {
                crate::vm::Inst::RepeatOne { mode, .. } => Some(*mode),
                _ => None,
            })
            .collect();
        assert_eq!(got.modes, want, "{name} ({variant:#x}): repeat modes");
        assert!(
            got.lead == lead_of(&f.ir),
            "{name} ({variant:#x}): lead: got = the common parts', wanted = the IR path's"
        );
        // The direct emit leaves UCP to the IR path, whose start bitmap
        // there is not the study's alone.
        let mut bitmap = false;
        if !ucp {
            let fast = fast_ok::<u8>(&f.ir, options);
            let info = finish(p, f, options, fast, true, false)
                .expect("finish")
                .info;
            assert_eq!(
                got.bitmap, info.first_bitmap,
                "{name} ({variant:#x}): start bitmap"
            );
            bitmap = got.bitmap.is_some();
        }
        Some(Checked {
            probe: got,
            captures: prog.captures > 0,
            bitmap,
        })
    }

    #[test]
    fn grouped_common_parts_are_the_ir_paths() {
        use crate::options::{
            CASELESS, DOTALL, NO_AUTO_CAPTURE, NO_AUTO_POSSESS, NO_START_OPTIMIZE, UCP, UNGREEDY,
        };
        let listed: Vec<Vec<u8>> = patterns()
            .into_iter()
            .chain(grouped())
            .chain(captured())
            .chain(escaped())
            .chain(digits())
            .chain(optional())
            .chain(negated())
            .chain(
                [
                    // Walks that scan past nested groups for a later `|`
                    // or the group's `)`.
                    "a*(?:(?:b)|a)",
                    "a*(?:(?:b|c)|a)",
                    "a*(?:(b)|a)",
                    "a*(?:b|(?:c)|a)",
                    "a+(?:x(?:y|z)|a)",
                    "a*(?:(?:b)?|c)a",
                    "a*(?:(?:b))?a",
                    "a*(?:(?:b)|c)?a",
                    "a*(?:(?:(?:b))|c)d",
                    "(?:a*|(?:b)|c)a",
                    "(?:a*b|(?:c)|d)a",
                    "a*?(?:(?:b)|a)",
                    "x*(?:y|(?:z))x",
                    "(?:a*(?:b)|c)a",
                    "(?:a*|b(?:c))a",
                    "(?:a*|(?:b)c)a",
                    "(?:a*|(?:b|c)d)a",
                ]
                .iter()
                .map(|s| s.as_bytes().to_vec()),
            )
            .collect();
        let made = generated_groups(6000);
        let bits = [
            DOTALL,
            UNGREEDY,
            NO_AUTO_POSSESS,
            CASELESS,
            UCP,
            NO_AUTO_CAPTURE,
            NO_START_OPTIMIZE,
        ];
        let (mut taken, mut bars, mut opts, mut caps, mut poss, mut maps, mut leads, mut deep) =
            (0, 0, 0, 0, 0, 0, 0, 0);
        let mut declined_deep = 0;
        for variant in 0..128u32 {
            let mut options = CompileOptions::default();
            for (k, b) in bits.iter().enumerate() {
                if variant & (1 << k) != 0 {
                    options.options |= b;
                }
            }
            for p in listed.iter().chain(made.iter()) {
                let Some(got) = common_checked(p, &options, variant) else {
                    if nesting(p) > crate::direct::grp_common::GROUP_DEPTH_MAX {
                        declined_deep += 1;
                    }
                    continue;
                };
                taken += 1;
                bars += usize::from(p.contains(&b'|'));
                opts += usize::from(p.windows(2).any(|w| w == b")?"));
                deep += usize::from(nesting(p) >= 4);
                caps += usize::from(got.captures);
                poss += usize::from(got.probe.modes.contains(&crate::vm::RepeatMode::Possessive));
                leads += usize::from(got.probe.lead.len > 0);
                maps += usize::from(got.bitmap);
            }
        }
        eprintln!(
            "grouped common: taken {taken}, with | {bars}, )? {opts}, captures {caps}, possessive {poss}, bitmaps {maps}, leads {leads}, nested 4+ {deep}, declined past the depth {declined_deep}"
        );
        assert!(
            taken >= 20000,
            "coverage: got = {taken} taken, wanted = at least 20000"
        );
        assert!(
            bars >= 5000,
            "coverage: got = {bars} with |, wanted = at least 5000"
        );
        assert!(
            opts >= 2000,
            "coverage: got = {opts} with )?, wanted = at least 2000"
        );
        assert!(
            caps >= 2000,
            "coverage: got = {caps} capturing, wanted = at least 2000"
        );
        assert!(
            poss >= 2000,
            "coverage: got = {poss} possessive, wanted = at least 2000"
        );
        assert!(
            maps >= 1000,
            "coverage: got = {maps} with a start bitmap, wanted = at least 1000"
        );
        assert!(
            leads >= 1000,
            "coverage: got = {leads} with a lead, wanted = at least 1000"
        );
        assert!(
            deep >= 500,
            "coverage: got = {deep} nested 4 deep or more, wanted = at least 500"
        );
        assert!(
            declined_deep >= 100,
            "coverage: got = {declined_deep} declined past the depth, wanted = at least 100"
        );
    }

    /// The grouped direct emit (`direct::grp::compile`) gives the IR
    /// path's program, by value, for every pattern it takes, with the IR
    /// path's lead and (outside UCP) start bitmap; and it takes every
    /// pattern the common parts take, but one with a repeated group or
    /// with every element a piece. Over the corpus of
    /// [`grouped_common_parts_are_the_ir_paths`], under each mix of its
    /// options.
    #[test]
    fn grouped_emit_equals_the_ir_path() {
        use crate::options::{
            CASELESS, DOTALL, NO_AUTO_CAPTURE, NO_AUTO_POSSESS, NO_START_OPTIMIZE, UCP, UNGREEDY,
        };
        let listed: Vec<Vec<u8>> = patterns()
            .into_iter()
            .chain(grouped())
            .chain(captured())
            .chain(escaped())
            .chain(digits())
            .chain(optional())
            .chain(negated())
            .chain(anchored())
            .collect();
        let made = generated_groups(6000);
        let bits = [
            DOTALL,
            UNGREEDY,
            NO_AUTO_POSSESS,
            CASELESS,
            UCP,
            NO_AUTO_CAPTURE,
            NO_START_OPTIMIZE,
        ];
        let (mut taken, mut bars, mut opts, mut caps, mut deep, mut runs) = (0, 0, 0, 0, 0, 0);
        for variant in 0..128u32 {
            let mut options = CompileOptions::default();
            for (k, b) in bits.iter().enumerate() {
                if variant & (1 << k) != 0 {
                    options.options |= b;
                }
            }
            for p in listed.iter().chain(made.iter()) {
                let name = String::from_utf8_lossy(p);
                let got = crate::direct::grp::compile::<u8>(p, &options, tables_of(&options));
                let common = crate::direct::grp_common::probe(p, &options).is_some();
                // What the emit declines that the common parts take: a
                // pattern of pieces alone (the sequence emitter's), a
                // repeated group, and CASELESS with UCP (as the sequence
                // emitter's option check).
                let pieces = !p.iter().any(|&u| matches!(u, b'(' | b')' | b'|'))
                    && p.first() != Some(&b'^')
                    && p.last() != Some(&b'$');
                let repeated = p
                    .windows(2)
                    .any(|w| w[0] == b')' && matches!(w[1], b'*' | b'+' | b'{'));
                let ci_ucp = options.options & CASELESS != 0 && options.options & UCP != 0;
                let Some((d, dl, db)) = got else {
                    assert!(
                        !common || pieces || repeated || ci_ucp,
                        "{name} ({variant:#x}): declined, wanted = taken (the common parts take it)"
                    );
                    continue;
                };
                assert!(
                    common,
                    "{name} ({variant:#x}): taken, but the common parts decline it"
                );
                taken += 1;
                bars += usize::from(p.contains(&b'|'));
                opts += usize::from(p.windows(2).any(|w| w == b")?"));
                caps += usize::from(d.captures > 0);
                deep += usize::from(nesting(p) >= 4);
                runs += usize::from(
                    d.insts
                        .iter()
                        .any(|i| matches!(i, crate::vm::Inst::Literal(_))),
                );
                let f = front::<u8>(p, &options).expect("front");
                let settings = Settings {
                    tables: tables_of(&options),
                    recursion_guard: None,
                    ordered: false,
                };
                let want = compile::compile::<u8>(&f.ir, &settings).expect("compile");
                assert!(
                    d == want,
                    "{name} ({variant:#x}): program: got = {:?}, wanted = {:?}",
                    d.insts,
                    want.insts
                );
                assert!(
                    dl == lead_of(&f.ir),
                    "{name} ({variant:#x}): lead: got = the grouped emit's, wanted = the IR path's"
                );
                if options.options & UCP == 0 {
                    let fast = fast_ok::<u8>(&f.ir, &options);
                    let info = finish(p, f, &options, fast, true, false)
                        .expect("finish")
                        .info;
                    assert_eq!(db, info.first_bitmap, "{name} ({variant:#x}): start bitmap");
                }
            }
        }
        eprintln!(
            "grouped emit: taken {taken}, with | {bars}, )? {opts}, captures {caps}, literal runs {runs}, nested 4+ {deep}"
        );
        assert!(
            taken >= 20000,
            "coverage: got = {taken} taken, wanted = at least 20000"
        );
        assert!(
            bars >= 5000,
            "coverage: got = {bars} with |, wanted = at least 5000"
        );
        assert!(
            opts >= 2000,
            "coverage: got = {opts} with )?, wanted = at least 2000"
        );
        assert!(
            caps >= 2000,
            "coverage: got = {caps} capturing, wanted = at least 2000"
        );
        assert!(
            runs >= 1000,
            "coverage: got = {runs} with a literal run, wanted = at least 1000"
        );
        assert!(
            deep >= 500,
            "coverage: got = {deep} nested 4 deep or more, wanted = at least 500"
        );
    }

    /// The grouped direct emit's possessive mask for `p`, read off its
    /// program (`direct::grp_mask::mask_of`) as the tier-up reads it; `None`
    /// when the emit declines `p`.
    fn grouped_mask(p: &[u8], options: &CompileOptions) -> Option<crate::direct::Mask> {
        crate::direct::grp::compile::<u8>(p, options, tables_of(options))
            .map(|(prog, _, _)| crate::direct::grp_mask::mask_of(&prog.insts))
    }

    /// The grouped direct emit's possessive mask
    /// (`direct::grp_mask::mask_of`), set on the IR by the tier-up's
    /// front (`front_kept`, `set_possessive_g`), gives `front`'s IR,
    /// repeats and all, for every pattern of
    /// [`grouped_emit_equals_the_ir_path`]'s corpus the emit takes under
    /// each of its 128 option mixes; and the front set the mask
    /// (`masks_set`) rather than deciding the repeats again.
    #[test]
    fn grouped_tier_up_keeps_the_possessive_mask() {
        use crate::options::{
            CASELESS, DOTALL, NO_AUTO_CAPTURE, NO_AUTO_POSSESS, NO_START_OPTIMIZE, UCP, UNGREEDY,
        };
        let listed: Vec<Vec<u8>> = patterns()
            .into_iter()
            .chain(grouped())
            .chain(captured())
            .chain(escaped())
            .chain(digits())
            .chain(optional())
            .chain(negated())
            .chain(anchored())
            .collect();
        let made = generated_groups(6000);
        let bits = [
            DOTALL,
            UNGREEDY,
            NO_AUTO_POSSESS,
            CASELESS,
            UCP,
            NO_AUTO_CAPTURE,
            NO_START_OPTIMIZE,
        ];
        let (mut masked, mut possessive, mut opts) = (0, 0, 0);
        for variant in 0..128u32 {
            let mut options = CompileOptions::default();
            for (k, b) in bits.iter().enumerate() {
                if variant & (1 << k) != 0 {
                    options.options |= b;
                }
            }
            for p in listed.iter().chain(made.iter()) {
                let name = String::from_utf8_lossy(p);
                let Some(mask) = grouped_mask(p, &options) else {
                    continue;
                };
                let Some((m, _)) = mask else {
                    continue;
                };
                masked += 1;
                possessive += usize::from(m != 0);
                opts += usize::from(p.windows(2).any(|w| w == b")?"));
                let set = super::masks_set();
                let kept = super::front_kept::<u8>(p, &options, mask, true)
                    .expect("a front")
                    .ir;
                assert_eq!(
                    super::masks_set(),
                    set + 1,
                    "{name} ({variant:#x}): mask {mask:?}: set: got = declined, wanted = set"
                );
                assert!(
                    kept == front::<u8>(p, &options).expect("a front").ir,
                    "{name} ({variant:#x}): mask {mask:?}: the tier-up's front IR: got = other, wanted = front's"
                );
            }
        }
        eprintln!("grouped mask: set {masked}, with a possessive bit {possessive}, with )? {opts}");
        assert!(
            masked >= 20000,
            "coverage: got = {masked} masks set, wanted = at least 20000"
        );
        assert!(
            possessive >= 5000,
            "coverage: got = {possessive} with a possessive bit, wanted = at least 5000"
        );
        assert!(
            opts >= 2000,
            "coverage: got = {opts} with )?, wanted = at least 2000"
        );
    }

    /// Patterns of alternatives and groups with `^` first or `$` last:
    /// the item benchmark shape (a 5-digit N among them), each anchor
    /// alone, before and after groups, literal runs, optional groups and
    /// repeats of every item kind (whose possessiveness reads `$`), a class
    /// of one character, the anchors alone, an anchor beside a top-level
    /// `|` or a comment; and anchors where none is one (inside a group,
    /// in the middle, repeated, escaped).
    fn anchored() -> Vec<Vec<u8>> {
        [
            "^(?:item|entry)-7-(\\d+)(?:-[a-z]+)?$",
            "^(?:item|entry)-123-(\\d+)(?:-[a-z]+)?$",
            "^(?:item|entry)-99999-(\\d+)(?:-[a-z]+)?$",
            "^(?:a|b)c",
            "(?:a|b)c$",
            "^(?:ab)",
            "(?:ab)$",
            "^(?:a)b+$",
            "^(?:a)[a-z]+$",
            "^(?:a)\\d+$",
            "^(?:a).+$",
            "^(?:a).*$",
            "(?:a)x*$",
            "^(?:a|b)?c",
            "^(?:a)?$",
            "(?:a|bc)d+$",
            "(?:a|b+)$",
            "(?:a+|b)$",
            "(?:a+)?$",
            "a*(?:b)?$",
            "a*(?:b|c)?$",
            "(a+)$",
            "(?:a+?)$",
            "a+?$",
            "[ab]+$",
            "[^a]+$",
            "[aA]+$",
            "[kK]*$",
            "\\d*$",
            "\\.+$",
            "\\*?$",
            "^(a)$",
            "^(?:x)(?:y)?$",
            "^abc",
            "abc$",
            "^a*b",
            "a+$",
            "k+$",
            "x[bb]+$",
            "x[b-b]*$",
            "^x$",
            "^",
            "$",
            "^$",
            "^\\$",
            "\\^a$",
            "^a|b",
            "a|b$",
            "^a|b$",
            "^a+|b+$",
            "(?#c)^a",
            "(?#c1)(?#c2)^a|b$",
            "(?#c)^(?:a|b)c$",
            "(?#c1)^python-requests\\/2\\.\\d+\\.\\d+$",
            "(?#c1)^\\/api\\/v[0-9]+\\/users\\/[0-9]+\\/(?:password|tokens|keys)$",
            "(?#c1)^Java\\/1\\.[4-8]\\.0_\\d+$",
            "(?#c1)^50[0-9]$",
            "a(?#c)^b",
            "(?#c)a^",
            "(?#c)(?:^a)",
            "(?#c)^^a",
            "a$(?#c)",
            "^(?#c)a+",
            "a+(?#c)$",
            "a^(?:b)",
            "(?:a)$b",
            "(?:a)^",
            "$(?:a)",
            "(?:^a)",
            "(?:a$)",
            "^*a",
            "^?(?:a)",
            "a$+",
        ]
        .iter()
        .map(|s| s.as_bytes().to_vec())
        .collect()
    }

    /// The grouped emit takes `^` past the comments a pattern starts
    /// with, as Suricata writes its rules' copies, and declines a `^`
    /// anywhere else (DE1 item 24).
    #[test]
    fn grouped_emit_takes_caret_after_leading_comments() {
        let options = CompileOptions::default();
        for (p, takes) in [
            ("(?#c)^a", true),
            ("(?#c1)(?#c2)^a|b$", true),
            ("(?#c1)^python-requests\\/2\\.\\d+\\.\\d+$", true),
            ("(?#c1)^50[0-9]$", true),
            ("a(?#c)^b", false),
            ("(?#c)a^b", false),
            ("(?#c)(?:^a)", false),
            ("(?#c)^^a", false),
            ("(?:a)(?#c)^", false),
        ] {
            let got =
                crate::direct::grp::compile::<u8>(p.as_bytes(), &options, tables_of(&options))
                    .is_some();
            assert_eq!(got, takes, "{p}: taken: got = {got}, wanted = {takes}");
        }
    }

    /// `p` past the comments it starts with.
    fn past_comments(mut p: &[u8]) -> &[u8] {
        while p.starts_with(b"(?#") {
            let Some(e) = p.iter().position(|&u| u == b')') else {
                break;
            };
            p = &p[e + 1..];
        }
        p
    }

    /// The common parts take `^` first and `$` last outside `MULTILINE`
    /// and `NEWLINE_NUL`, and give the IR path's answers there
    /// ([`common_checked`]): over [`anchored`] and generated patterns
    /// with `^`, `$` or both added, under each mix of the options that
    /// change them, `DOLLAR_ENDONLY` and `MULTILINE` among them, and each
    /// newline convention. A pattern with an anchor taken under
    /// `MULTILINE` or `NEWLINE_NUL` fails.
    #[test]
    fn grouped_common_parts_take_anchors() {
        use crate::options::{
            CASELESS, DOLLAR_ENDONLY, DOTALL, MULTILINE, NO_AUTO_POSSESS, NO_START_OPTIMIZE,
            UNGREEDY,
        };
        let mut pats = anchored();
        for p in generated_groups(600) {
            pats.push([b"^".as_slice(), &p].concat());
            pats.push([p.as_slice(), b"$"].concat());
            pats.push([b"^".as_slice(), &p, b"$"].concat());
            pats.push([b"(?#c)^".as_slice(), &p].concat());
            pats.push([b"(?#a)(?#b)^".as_slice(), &p, b"$"].concat());
        }
        let bits = [
            DOTALL,
            UNGREEDY,
            NO_AUTO_POSSESS,
            CASELESS,
            MULTILINE,
            DOLLAR_ENDONLY,
            NO_START_OPTIMIZE,
        ];
        let (mut circ, mut doll, mut poss, mut leads, mut maps, mut refused) = (0, 0, 0, 0, 0, 0);
        let mut item = 0;
        for variant in 0..(1u32 << bits.len()) * 6 {
            let mut options = CompileOptions::default();
            for (k, b) in bits.iter().enumerate() {
                if (variant / 6) & (1 << k) != 0 {
                    options.options |= b;
                }
            }
            options.newline = variant % 6 + 1;
            let lines = options.options & MULTILINE != 0 || options.newline == 6;
            for p in &pats {
                let name = String::from_utf8_lossy(p);
                // `^` is the first unit past the leading comments.
                let first = past_comments(p).first();
                let anchored = first == Some(&b'^') || p.last() == Some(&b'$');
                let Some(got) = common_checked(p, &options, variant) else {
                    refused += usize::from(anchored && lines);
                    continue;
                };
                // The anchor's units: `^` the first, `$` the last but an
                // escaped one (`\$`).
                let has_circ = first == Some(&b'^');
                let has_doll = p.last() == Some(&b'$') && !p.ends_with(b"\\$");
                assert!(
                    !(lines && (has_circ || has_doll)),
                    "{name} ({variant:#x}): an anchor taken under MULTILINE or NEWLINE_NUL"
                );
                circ += usize::from(has_circ);
                doll += usize::from(has_doll);
                if has_doll
                    && p.len() >= 2
                    && matches!(p[p.len() - 2], b'*' | b'+' | b'?')
                    && got.probe.modes.last() == Some(&crate::vm::RepeatMode::Possessive)
                {
                    poss += 1;
                }
                leads += usize::from(has_circ && got.probe.lead.len > 0);
                maps += usize::from(got.bitmap);
                item += usize::from(p.starts_with(b"^(?:item|entry)-"));
            }
        }
        eprintln!(
            "grouped common anchors: ^ {circ}, $ {doll}, possessive before $ {poss}, leads after ^ {leads}, bitmaps {maps}, item shapes {item}, refused under MULTILINE or NUL {refused}"
        );
        for (what, got, least) in [
            ("taken with ^", circ, 20000),
            ("taken with $", doll, 20000),
            ("possessive before $", poss, 2000),
            ("with a lead after ^", leads, 2000),
            ("with a start bitmap", maps, 5000),
            ("item shapes", item, 150),
            ("refused under MULTILINE or NUL", refused, 20000),
        ] {
            assert!(
                got >= least,
                "coverage: got = {got} {what}, wanted = at least {least}"
            );
        }
    }

    /// The sequence emitter (`direct::compile`) declines a pattern with
    /// a group, an alternation or an anchor, and leaves it to the grouped
    /// emit or the IR path.
    #[test]
    fn sequence_emit_leaves_groups_to_the_ir_path() {
        for variant in 0..16 {
            let mut options = CompileOptions::default();
            if variant & 1 != 0 {
                options.options |= crate::options::DOTALL;
            }
            if variant & 2 != 0 {
                options.options |= crate::options::UNGREEDY;
            }
            if variant & 4 != 0 {
                options.options |= crate::options::NO_AUTO_POSSESS;
            }
            if variant & 8 != 0 {
                options.options |= crate::options::CASELESS;
            }
            for p in grouped()
                .into_iter()
                .chain(captured())
                .chain(escaped())
                .chain(digits())
                .chain(optional())
                .chain(negated())
            {
                assert!(
                    crate::direct::compile::<u8>(&p, &options, tables_of(&options)).is_none(),
                    "{} (variant {variant}): taken: got = taken, wanted = declined",
                    String::from_utf8_lossy(&p)
                );
            }
        }
        // Each decline, after a run the loop has read and emitted.
        let options = CompileOptions::default();
        for p in [
            &b"ab[c-e]+x\\d"[..],
            b"a*b\\*",
            b"[a-z]+7\\d",
            b"abc(d)",
            b"ab|c",
            b"abc)",
            b"x*y$",
            b"abc^",
            b"a(?#x)b",
            b"a{2}",
            b"\x80",
        ] {
            assert!(
                crate::direct::compile::<u8>(p, &options, tables_of(&options)).is_none(),
                "{p:?}: taken: got = taken, wanted = declined"
            );
        }
    }

    /// A direct emit's tier-up, which keeps a copy of the fast tier's VM
    /// program and sets the possessive repeats from the direct emit's
    /// decisions (`finish_kept`, `front_kept`), gives the IR path's full
    /// compile: the same facts, VM program and side tables, lead, tables
    /// and linear engine.
    #[test]
    fn direct_tier_up_is_the_full_compile() {
        let copies = super::kept_copies();
        let mut kept = 0;
        let mut possessed = 0;
        let mut grouped_kept = 0;
        for variant in 0..16 {
            let mut options = CompileOptions::default();
            if variant & 1 != 0 {
                options.options |= crate::options::DOTALL;
            }
            if variant & 2 != 0 {
                options.options |= crate::options::UNGREEDY;
            }
            if variant & 4 != 0 {
                options.options |= crate::options::NO_AUTO_POSSESS;
            }
            if variant & 8 != 0 {
                options.options |= crate::options::CASELESS;
            }
            for p in patterns() {
                let Ok(re) = crate::regex::Regex::<u8>::new(&p, &options) else {
                    continue;
                };
                let Some(t) = re.tiered().tier() else {
                    continue;
                };
                if t.direct.is_none() {
                    continue;
                }
                kept += 1;
                let name = format!("{} variant {variant}", String::from_utf8_lossy(&p));
                if tier_up_is_the_full_compile(&re, t, &p, &options, &name) {
                    possessed += 1;
                }
            }
            // The grouped emit's route: a pattern it takes reaches the
            // engine as a grouped direct emit that keeps no mask; its
            // tier-up reads the mask off the program (`mask_of`, some
            // within 64 repeats), sets it (`masks_set`) and is the full
            // compile.
            for p in grouped()
                .into_iter()
                .chain(captured())
                .chain(optional())
                .chain(negated())
                .chain(anchored())
            {
                let Some(mask) = grouped_mask(&p, &options) else {
                    continue;
                };
                let name = format!("{} variant {variant}", String::from_utf8_lossy(&p));
                let re = crate::regex::Regex::<u8>::new(&p, &options).expect("compiles");
                let t = re.tiered().tier().expect("a fast tier");
                let d = t.direct.unwrap_or_else(|| {
                    panic!("{name}: direct: got = None, wanted = the grouped emit")
                });
                assert!(d.grouped, "{name}: grouped: got = false, wanted = true");
                assert_eq!(d.possess(), None, "{name}: the compile's mask");
                assert!(
                    mask.is_some(),
                    "{name}: possess mask: got = None, wanted = Some"
                );
                grouped_kept += 1;
                kept += 1;
                let set = super::masks_set();
                tier_up_is_the_full_compile(&re, t, &p, &options, &name);
                assert!(
                    super::masks_set() > set,
                    "{name}: masks set: got = none, wanted = the tier-up's"
                );
            }
        }
        // A repeated group is left to the IR path.
        let re = crate::regex::Regex::<u8>::new(b"x(?:y|z)+N", &CompileOptions::default())
            .expect("compiles");
        assert!(
            re.tiered().tier().is_none_or(|t| t.direct.is_none()),
            "x(?:y|z)+N: direct: got = Some, wanted = None"
        );
        assert!(
            kept >= 800 && possessed >= 50,
            "direct tier-ups: got = {kept} ({possessed} with a possessive repeat), wanted = at least 800 (50)"
        );
        eprintln!(
            "direct tier-ups: {kept}, {possessed} with a possessive repeat, {grouped_kept} grouped"
        );
        assert!(
            grouped_kept >= 1000,
            "grouped tier-ups: got = {grouped_kept}, wanted = at least 1000"
        );
        assert_eq!(
            super::kept_copies() - copies,
            kept,
            "direct tier-ups that kept the copied program"
        );
    }

    /// Tiers up `re`, a direct emit of `p` on the fast tier `t`, checks
    /// that the tier-up kept the copied program (`kept_copies`; one that
    /// falls back to `front` and `finish` gives the same values, so only
    /// the count shows it), and compares it with `compile_full`: the
    /// facts, VM program and side
    /// tables, lead, name and mark tables, and linear engine's IR. Whether
    /// the program has a possessive repeat.
    ///
    /// The tier-up's front is compared with `front`'s first, IR and all:
    /// the linear engine keeps its IR with each repeat's written greed
    /// restored (`Pending::finish`), so nothing compared after the tier-up
    /// shows which repeats the front made possessive.
    fn tier_up_is_the_full_compile(
        re: &crate::regex::Regex<u8>,
        t: &super::Tier<u8>,
        p: &[u8],
        options: &CompileOptions,
        name: &str,
    ) -> bool {
        let d = t.direct.expect("a direct emit");
        let mask = super::tier_mask(d, &super::kept_program(t, re).expect("a copy"));
        assert!(
            super::front_kept::<u8>(p, options, mask, d.grouped)
                .expect("a front")
                .ir
                == front::<u8>(p, options).expect("a front").ir,
            "{name}: the tier-up's front IR"
        );
        let copies = super::kept_copies();
        super::tier_up(re, t, None);
        assert_eq!(
            super::kept_copies(),
            copies + 1,
            "{name}: tier-ups that kept the copied program"
        );
        let up = re.tiered().upgraded().expect("tiered up");
        let full = super::compile_full::<u8>(p, options).expect("compiles");
        let (a, b) = (
            up.program.vm.as_ref().expect("a VM program"),
            full.program.vm.as_ref().expect("a VM program"),
        );
        assert_eq!(up.info, full.info, "{name}: Info");
        assert!(a.as_program() == b.as_program(), "{name}: VM program");
        assert!(
            a.class_low() == b.class_low()
                && a.class_runs() == b.class_runs()
                && a.pos_regs() == b.pos_regs()
                && a.memo_plan() == b.memo_plan(),
            "{name}: side tables"
        );
        assert_eq!(up.program.gate.lead, full.program.gate.lead, "{name}: lead");
        assert_eq!(up.name_table, full.name_table, "{name}: names");
        assert_eq!(up.marks, full.marks, "{name}: marks");
        match (up.program.linear(), full.program.linear()) {
            (Some(x), Some(y)) => assert!(x.ir() == y.ir(), "{name}: linear IR"),
            (None, None) => {}
            _ => panic!("{name}: linear engine: got = one, wanted = the other"),
        }
        a.as_program().insts.iter().any(|i| {
            matches!(
                i,
                crate::vm::Inst::RepeatOne {
                    mode: crate::vm::RepeatMode::Possessive,
                    ..
                }
            )
        })
    }

    /// The direct emit keeps a possessive mask for at most 64 repeats
    /// (`compile_possess`); past that it keeps none, and the tier-up
    /// decides the repeats itself (`front_kept` of `None`) but still keeps
    /// the copied program (`finish_kept`). Either way it is the full
    /// compile.
    #[test]
    fn direct_tier_up_past_the_mask_is_the_full_compile() {
        let options = CompileOptions::default();
        let copies = super::kept_copies();
        let mut kept = 0;
        // `x` then `a+b*` repeated: auto-possessification makes each `b*`
        // possessive, as an `a` follows it, and leaves each `a+`, which a
        // `b*` may let an `a` follow.
        for (pairs, tail, masked) in [
            (32, "", true),
            (32, "a+", false),
            (33, "", false),
            (450, "", false),
        ] {
            let p = format!("x{}{tail}", "a+b*".repeat(pairs)).into_bytes();
            let repeats = 2 * pairs + tail.len() / 2;
            let name = format!("{repeats} repeats");
            let (_, _, _, mask) =
                crate::direct::compile_possess::<u8>(&p, &options, tables_of(&options))
                    .expect("the direct emit takes it");
            assert_eq!(
                mask.is_some(),
                masked,
                "{name}: mask: got = {mask:?}, wanted = one: {masked}"
            );
            if let Some((_, n)) = mask {
                assert_eq!(n as usize, repeats, "{name}: masked repeats");
            }
            let re = crate::regex::Regex::<u8>::new(&p, &options).expect("compiles");
            let t = re.tiered().tier().expect("the fast tier");
            let direct = t.direct.expect("a direct emit");
            assert_eq!(direct.possess(), mask, "{name}: the tier's mask");
            assert!(
                tier_up_is_the_full_compile(&re, t, &p, &options, &name),
                "{name}: possessive: got = none, wanted = some"
            );
            kept += 1;
        }
        // Past 64 repeats `front_kept` takes `front`, but the tier-up still
        // keeps the copy.
        assert_eq!(
            super::kept_copies() - copies,
            kept,
            "tier-ups that kept the copied program"
        );
    }

    /// The grouped direct emit's mask never reaches the 64 repeats past
    /// which [`direct_tier_up_past_the_mask_is_the_full_compile`]'s keeps
    /// none: its budget, `4 * (2 * E + 1) * R` below 1000 for `E`
    /// elements and `R` repeats (`grp_common::Budget`), declines the
    /// pattern long before. At the budget, 9 repeated pieces get a mask of
    /// 9 and the tier-up sets it; 10 decline, as do 64 and 66, which then
    /// compile by the IR path. `(?:a)b+b+` followed by 56 `c`s is 984,
    /// taken, and by 57 exactly 1000, declined.
    #[test]
    fn grouped_tier_up_at_the_budget_is_the_full_compile() {
        let options = CompileOptions::default();
        let taken = |p: &[u8]| grouped_mask(p, &options);
        for (p, n) in [
            (format!("(?:a){}", "b+".repeat(9)), 9),
            (format!("(?:a)b+b+{}", "c".repeat(56)), 2),
        ] {
            let p = p.into_bytes();
            let name = String::from_utf8_lossy(&p).into_owned();
            let mask =
                taken(&p).unwrap_or_else(|| panic!("{name}: got = declined, wanted = taken"));
            assert_eq!(mask.map(|(_, r)| r), Some(n), "{name}: masked repeats");
            let re = crate::regex::Regex::<u8>::new(&p, &options).expect("compiles");
            let t = re.tiered().tier().expect("the fast tier");
            let d = t.direct.expect("a direct emit");
            assert!(d.grouped, "{name}: grouped: got = false, wanted = true");
            let vm = super::kept_program(t, &re).expect("a copy");
            assert_eq!(super::tier_mask(d, &vm), mask, "{name}: the tier-up's mask");
            let set = super::masks_set();
            tier_up_is_the_full_compile(&re, t, &p, &options, &name);
            assert!(
                super::masks_set() > set,
                "{name}: masks set: got = none, wanted = the tier-up's"
            );
        }
        for p in [
            format!("(?:a){}", "b+".repeat(10)),
            format!("(?:a)b+b+{}", "c".repeat(57)),
            format!("(?:a|b){}", "a+b*".repeat(32)),
            format!("(?:a|b){}(?:c)?", "a+b*".repeat(32)),
            format!("(?:a|b){}", "a+b*".repeat(33)),
        ] {
            let p = p.into_bytes();
            let name = String::from_utf8_lossy(&p).into_owned();
            assert!(
                taken(&p).is_none(),
                "{name}: got = taken, wanted = declined by the budget"
            );
            let re = crate::regex::Regex::<u8>::new(&p, &options).expect("compiles");
            assert!(
                re.tiered().tier().is_none_or(|t| t.direct.is_none()),
                "{name}: direct emit: got = one, wanted = the IR path"
            );
        }
    }

    /// The size limit comes before verification, as upstream checks
    /// `max_pattern_compiled_length` before it allocates the compiled
    /// pattern: a program over the limit reports
    /// `PCRE2_ERROR_PATTERN_COMPILED_SIZE_TOO_BIG`, and neither a compile
    /// (the IR path's or the direct emit's) nor a direct emit's tier-up
    /// verifies the program or takes the kept copy first
    /// (`verifications`, `kept_copies`).
    #[test]
    fn size_limit_comes_before_verification() {
        let too_big = crate::codes::ERROR_PATTERN_COMPILED_SIZE_TOO_BIG;
        let p = &b"abc"[..];
        let options = CompileOptions::default();
        let capped = CompileOptions {
            max_pattern_compiled_length: 1,
            ..CompileOptions::default()
        };

        let verified = super::verifications();
        assert!(
            super::compile_full::<u8>(p, &options).is_ok(),
            "the IR path: got = an error, wanted = a compile"
        );
        assert_eq!(
            super::verifications(),
            verified + 1,
            "the IR path: programs verified"
        );
        for (name, r) in [
            (
                "the IR path",
                super::compile_full::<u8>(p, &capped).map(|_| ()),
            ),
            (
                "a compile",
                crate::regex::Regex::<u8>::new(p, &capped).map(|_| ()),
            ),
        ] {
            assert_eq!(
                r.err().map(|e| e.code),
                Some(too_big),
                "{name} over the limit: error"
            );
        }
        assert_eq!(
            super::verifications(),
            verified + 1,
            "programs verified over the limit"
        );

        let re = crate::regex::Regex::<u8>::new(p, &options).expect("compiles");
        let t = re.tiered().tier().expect("the fast tier");
        let d = t.direct.expect("a direct emit");
        let tier_up = |options: &CompileOptions| {
            let vm = super::kept_program(t, &re).expect("a copy");
            let front = super::front_kept::<u8>(p, options, super::tier_mask(d, &vm), d.grouped)
                .expect("a front");
            super::finish_kept(p, front, options, vm, true).map(|_| ())
        };
        let copies = super::kept_copies();
        let verified = super::verifications();
        assert!(
            tier_up(&options).is_ok(),
            "tier-up: got = an error, wanted = a compile"
        );
        assert_eq!(super::kept_copies(), copies + 1, "tier-up: kept copies");
        assert_eq!(
            tier_up(&capped).err().map(|e| e.code),
            Some(too_big),
            "tier-up over the limit: error"
        );
        assert_eq!(
            super::kept_copies(),
            copies + 1,
            "tier-up over the limit: kept copies"
        );
        assert_eq!(
            super::verifications(),
            verified,
            "tier-ups: programs verified"
        );
    }

    #[test]
    fn direct_emit_takes_sequences_only() {
        let options = CompileOptions::default();
        for (p, takes) in [
            (&b""[..], true),
            (b"a", true),
            (b"abc def", true),
            (b"a.c", true),
            (b".", true),
            (b"..ab.", true),
            (b"a*", true),
            (b"a+?b*+[ab]?", true),
            (b".*", true),
            (b"a**", false),
            (b"a*+?", false),
            (b"*a", false),
            (b"a{2}", false),
            (b"a{,2}", false),
            (b"(a)", false),
            (b"a\\d", false),
            (b"\\*a", false),
            (b"a(?#x)b", false),
            (b"[a]", false),
            (b"[ab]", true),
            (b"[aA]", true),
            (b"[Aa]", true),
            (b"[zZ]x", true),
            (b"[sS]", false),
            (b"[iI]", false),
            (b"[Ii]", false),
            (b"[aAa]", false),
            (b"[aAA]", false),
            (b"[aAb]", true),
            (b"[kK]", false),
            (b"[1a]", true),
            (b"[aa]", true),
            (b"[abc]", true),
            (b"x[a1Z]y.", true),
            (b"[aab]", true),
            (b"[^abc]", true),
            (b"[^aA]", true),
            (b"[^a-z]", true),
            (b"[^a]", false),
            (b"[^^a]", false),
            (b"[^]a]", false),
            (b"[^", false),
            (b"[a-c]", true),
            (b"[a-cx]", true),
            (b"[a-a]", false),
            (b"[c-a]", false),
            (b"[a-]", false),
            (b"[-a]", false),
            (b"[a-c-e]", false),
            (b"[a-\\d]", false),
            (b"[abc", false),
            (b"[ab.]", false),
            (b"[abc]]", false),
            (b"[abc]*", true),
            (b"[abc]*?", true),
            (b"[?&]", true),
            (b"[a_]", true),
            (b"[!-/]", true),
            (b"[!~]", true),
            (b"[ ~]", false),
            (b"[/-!]", false),
            (b"[:ab:]", false),
            (b"[.ab.]", false),
            (b"[=ab=]", false),
            (b"[a:]", false),
            (b"[a\\]]", false),
            (b"[a\x7f]", false),
            (b"\x80", false),
        ] {
            let got = crate::direct::compile::<u8>(p, &options, tables_of(&options)).is_some();
            assert_eq!(got, takes, "{p:?}: taken: got = {got}, wanted = {takes}");
        }
        // A sequence with a repeat takes fewer than POSSESS_MAX pieces, so
        // that auto-possessification decides every repeat; one with none
        // takes any number.
        let max = cg_pcre2_syntax::subset::POSSESS_MAX;
        for (pieces, repeat, takes) in [
            (max - 1, true, true),
            (max, true, false),
            (max, false, true),
            (3 * max, false, true),
        ] {
            let mut p = vec![b'a'; pieces];
            if repeat {
                p.push(b'*');
            }
            let got = crate::direct::compile::<u8>(&p, &options, tables_of(&options)).is_some();
            assert_eq!(
                got, takes,
                "{pieces} pieces, repeat {repeat}: taken: got = {got}, wanted = {takes}"
            );
        }
        // The repeat first, then pieces to the bound: plain characters, or
        // repeats the first one's lookahead reads to the end.
        for (rest, pieces, takes) in [
            (&b"b"[..], max - 1, true),
            (b"b", max, false),
            (b"b?", max - 1, true),
            (b"b?", max, false),
        ] {
            let mut p = b"a*".to_vec();
            for _ in 1..pieces {
                p.extend_from_slice(rest);
            }
            let got = crate::direct::compile::<u8>(&p, &options, tables_of(&options)).is_some();
            assert_eq!(
                got, takes,
                "a* then {rest:?} to {pieces} pieces: taken: got = {got}, wanted = {takes}"
            );
        }
        // Written caselessly: literals and `.`, repeated or not, but no
        // class (its characters' cases fold), and not under UCP.
        let mut caseless = CompileOptions::default();
        caseless.options |= crate::options::CASELESS;
        let mut ucp = caseless.clone();
        ucp.options |= crate::options::UCP;
        let mut ucp_only = CompileOptions::default();
        ucp_only.options |= crate::options::UCP;
        for (p, o, takes) in [
            (&b"abc"[..], &caseless, true),
            (b"a*B+1?.", &caseless, true),
            (b"Kk", &caseless, true),
            (b"[ab]", &caseless, false),
            (b"a[^b]", &caseless, false),
            (b"ab*c.[de]", &caseless, false),
            (b"ab*c.[de]", &options, true),
            (b"abc", &ucp, false),
            (b"1", &ucp, false),
            (b"(?i)", &options, true),
            (b"(?i)abc", &options, true),
            (b"(?i)a*B+1?.", &options, true),
            (b"(?i)Kk", &caseless, true),
            (b"(?i)[ab]", &options, false),
            (b"(?i)(?i)a", &options, false),
            (b"(?is)a", &options, false),
            (b"(?i:a)", &options, false),
            (b"(?i", &options, false),
            (b"(?i)*", &options, false),
            (b"a(?i)b", &options, false),
            (b"(?i)a", &ucp_only, false),
        ] {
            let got = crate::direct::compile::<u8>(p, o, tables_of(o)).is_some();
            assert_eq!(
                got, takes,
                "{p:?} caseless: taken: got = {got}, wanted = {takes}"
            );
        }
    }
}

#[cfg(test)]
mod refused_check_tests {
    use super::*;
    use cg_pcre2_syntax::ir::{Greed, NodeKind};

    /// A pattern whose possessive check refuses a repeat the pass made
    /// possessive runs on the VM alone: `Pending::finish` gives the IR back
    /// as it was given, and `compile` makes the literal facts from it, as
    /// for every pattern without a linear program. No pattern known reaches
    /// the refusal (cg-pcre2's pass declines where the check would, ABI-029),
    /// so `item-\S+\v`'s `\S+` (`\S` and `\v` share `\x85`) is made
    /// possessive by hand here.
    #[test]
    fn a_refused_possessive_check_gives_the_ir_back() {
        let options = CompileOptions::default();
        let ir = parse_and_lower::<u8>(br"item-\S+\v", &options).unwrap();
        let tables = Tables::default();
        let pending = Pending::new(&ir, &tables).unwrap();
        let mut changed = ir.clone();
        let mut made = 0;
        for n in changed.nodes.iter_mut() {
            if let NodeKind::Repeat(r) = &mut n.kind {
                r.greed = Greed::Possessive;
                made += 1;
            }
        }
        assert_eq!(made, 1, "repeats made possessive");
        let Err(back) = pending.finish(changed.clone(), tables) else {
            panic!("check: got = accepted, wanted = refused");
        };
        assert_eq!(*back, changed, "the IR given back");
        assert!(
            literals::analyze(&back, &options, literals::WORK_LIMIT)
                .literals
                .prefixes
                .is_some(),
            "facts from the IR given back: got = none, wanted = prefixes"
        );
    }
}

// The fast tier's tier-up (verus/theorems/CT1.md item 5): a failed one
// is retried, and the JIT mapper reaches the full compile.
#[cfg(test)]
mod tier_up_tests {
    use super::*;
    use crate::linear::native::{Encoded, EncodedFind, Mapper, NativeCode, NativeFindCode};
    use crate::options::{MatchOptions, UNSET};
    use crate::regex::{MatchState, MatchStatus};

    /// Maps nothing: only whether a program holds it is tested.
    struct Refuse;
    impl Mapper for Refuse {
        fn map(&self, _: &Encoded) -> Option<NativeCode> {
            None
        }
        fn map_find(&self, _: &EncodedFind) -> Option<NativeFindCode> {
            None
        }
    }

    /// A pattern the fast tier takes, with study facts its fast compile
    /// leaves out (a minimum length of 4, a first code unit).
    const PATTERN: &[u8] = b"abc+d";

    fn fast() -> Regex<u8> {
        let re = Regex::new(PATTERN, &CompileOptions::default()).unwrap();
        assert!(
            re.before_tier_up(),
            "fresh compile: got = tiered up, wanted = fast tier"
        );
        re
    }

    /// A fast-tier program that opens with `^` or `\A` searches the start
    /// offset alone, as the full compile's study has it, and answers as the
    /// full compile does at every start offset, `PCRE2_NOTBOL` or not
    /// (#1376); one that does not open so keeps searching every start.
    #[test]
    fn a_fast_tier_anchor_searches_the_start_alone() {
        let dotall = CompileOptions {
            options: crate::options::DOTALL,
            ..CompileOptions::default()
        };
        let cases: [(&[u8], bool); 9] = [
            (b"^/usr/(.*/)?lib(/.*)?$", true),
            (b"^/usr/bin/[a-z]+", true),
            (b"^ab", true),
            (b"\\Aab", true),
            (b"^", true),
            (b"^a|b", false),
            (b"(^a)", false),
            (b"a^", false),
            (b"(?m)^ab", false),
        ];
        let subjects: [&[u8]; 9] = [
            b"x\nab",
            b"",
            b"ab",
            b"xab",
            b"/usr/lib",
            b"/usr/x/lib/y",
            b"a/usr/lib",
            b"/usr/bin/ls",
            b"ba",
        ];
        for (p, anchored) in cases {
            let fresh = || Regex::new(p, &dotall).unwrap();
            let re = fresh();
            assert!(
                re.before_tier_up(),
                "{p:?}: got = tiered up, wanted = fast tier"
            );
            assert_eq!(
                re.active().0.facts.anchored,
                anchored,
                "{p:?}: fast tier anchored"
            );
            let full = Regex::new_tiered_up(p, &dotall).unwrap();
            for s in subjects {
                for start in 0..=s.len() {
                    for o in [0, crate::options::NOTBOL] {
                        let opts = MatchOptions::with_options(o);
                        let (mut st1, mut st2) = (MatchState::new(), MatchState::new());
                        let (mut ov1, mut ov2) = ([UNSET; 6], [UNSET; 6]);
                        let got = fresh()
                            .match_at(s, start, &opts, &mut st1, &mut ov1)
                            .map(|m| m.status);
                        let want = full
                            .match_at(s, start, &opts, &mut st2, &mut ov2)
                            .map(|m| m.status);
                        assert_eq!(got, want, "{p:?} on {s:?} from {start}, options {o:#x}");
                        assert_eq!(
                            ov1, ov2,
                            "{p:?} on {s:?} from {start}, options {o:#x}: ovector"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn a_failed_tier_up_is_retried() {
        let full = Regex::new_tiered_up(PATTERN, &CompileOptions::default()).unwrap();
        let want = full.info().clone();
        assert_eq!(want.min_length, 4);
        let re = fast();
        refuse_tier_up(true);
        let failed = re.info().clone();
        // A call past the tier's subject length tiers up, fails again, and
        // is answered on the fast tier's program.
        let mut subject = vec![b'x'; 2 * TIER_REST];
        subject.extend_from_slice(b"abccd");
        let mut ov = [UNSET; 2];
        let r = re.match_at(
            &subject,
            0,
            &MatchOptions::default(),
            &mut MatchState::new(),
            &mut ov,
        );
        let still_fast = re.before_tier_up();
        refuse_tier_up(false);
        assert_eq!(r.map(|o| o.status), Ok(MatchStatus::Matched));
        assert_eq!(ov, [2 * TIER_REST, 2 * TIER_REST + 5]);
        assert!(
            still_fast,
            "after failed tier-ups: got = tiered up, wanted = fast tier"
        );
        assert_eq!(
            failed.min_length, 0,
            "facts after a failed tier-up: got = {failed:?}"
        );
        assert_eq!(failed.first_code_type, crate::options::CodeUnitKind::None);
        let info = re.info();
        assert!(
            !re.before_tier_up(),
            "after a retried tier-up: got = fast tier, wanted = tiered up"
        );
        assert_eq!(*info, want);
    }

    /// An IR-path fast compile (the direct emits take no pattern under
    /// UCP) runs no pending check and keeps no front; its tier-up makes
    /// the full compile from the pattern, linear engine included (#1259).
    #[test]
    fn a_fast_front_skips_the_pending_check() {
        let options = CompileOptions {
            options: crate::options::UCP,
            ..CompileOptions::default()
        };
        let fast = front_in::<u8>(PATTERN, &options, true).unwrap();
        let full = front_in::<u8>(PATTERN, &options, false).unwrap();
        assert!(fast.fast && fast.pending.is_none(), "fast front: {fast:?}");
        assert!(!full.fast && full.pending.is_some(), "full front: {full:?}");
        assert!(fast.ir == full.ir, "the fronts' IR differ");

        let re = Regex::new(PATTERN, &options).unwrap();
        assert!(re.before_tier_up() && re.tiered().tier().unwrap().direct.is_none());
        re.tier_up_for_tests();
        let up = re.tiered().upgraded().expect("a tier-up");
        let want = compile_full::<u8>(PATTERN, &options).unwrap();
        assert!(up.program.linear().is_some(), "tier-up: no linear engine");
        assert_eq!(up.info, want.info);
        assert_eq!(
            up.program.vm().map(|v| v.as_program().insts.clone()),
            want.program.vm().map(|v| v.as_program().insts.clone())
        );
    }

    #[test]
    fn jit_compile_before_tier_up_reaches_the_full_compile() {
        static MAPPER: Refuse = Refuse;
        let re = fast();
        assert!(!re.jit_compile(&MAPPER));
        re.tier_up_for_tests();
        assert!(!re.before_tier_up());
        assert!(
            re.program().vm().unwrap().bt_cell().recorded(),
            "full compile's mapper: got = none, wanted = recorded"
        );
        // The linear engine takes it too (`hand_on`): its mapper cell is
        // set, so the C API's native entry is asked.
        assert!(
            re.program().linear().unwrap().entry_may_jit(0).is_some(),
            "full compile's linear mapper: got = none, wanted = recorded"
        );
    }

    #[test]
    fn jit_compile_racing_tier_up_reaches_the_full_compile() {
        static MAPPER: Refuse = Refuse;
        let rounds = if cfg!(miri) { 4 } else { 500 };
        for round in 0..rounds {
            let re = fast();
            let start = std::sync::Barrier::new(2);
            std::thread::scope(|s| {
                s.spawn(|| {
                    start.wait();
                    re.jit_compile(&MAPPER);
                });
                start.wait();
                re.tier_up_for_tests();
            });
            assert!(!re.before_tier_up());
            assert!(
                re.program().vm().unwrap().bt_cell().recorded(),
                "round {round}: full compile's mapper: got = none, wanted = recorded"
            );
            assert!(
                re.program().linear().unwrap().entry_may_jit(0).is_some(),
                "round {round}: full compile's linear mapper: got = none, wanted = recorded"
            );
        }
    }
}

/// The compact copy of the gate's reject test (`driver::QuickGate`,
/// #1337) rules a call out only where the gate does, and so only calls
/// with no match.
#[cfg(test)]
mod quick_gate_tests {
    use super::*;
    use crate::options::{CASELESS, MatchOptions, PARTIAL_SOFT, UNSET};
    use crate::regex::MatchState;

    fn compile(pattern: &[u8], options: u32) -> Regex {
        Regex::new_tiered_up(pattern, &CompileOptions::with_options(options)).unwrap()
    }

    fn matches(re: &Regex, s: &[u8], mo: &MatchOptions) -> bool {
        let mut st = MatchState::new();
        let mut ov = vec![UNSET; 2 * (re.capture_count() as usize + 1)];
        re.match_with_callout(s, 0, mo, &mut st, &mut ov, None)
            .is_ok_and(|o| o.status == crate::regex::MatchStatus::Matched)
    }

    #[test]
    fn the_copy_rules_out_only_what_the_gate_does() {
        let patterns: [(&[u8], u32, bool); 9] = [
            (br"^/api/v1/users$", 0, true),
            (br"^/api/v1/users/(?<id>\d+)$", 0, true),
            (br"^/users/(?<slug>[\w-]+)\.(?<fmt>html|json)$", 0, true),
            (br"^/API/v1/Reports/(\d+)", CASELESS, true),
            (br"^abcdefghijklmnopqrstuvwxyz", 0, true),
            (br"^a", 0, true),
            (br"/api/v1/users", 0, false),
            (br"^(?<=x)/api", 0, false),
            (br"^[a-z_][a-z0-9_]{2,31}$", CASELESS, false),
        ];
        let subjects: [&[u8]; 16] = [
            b"",
            b"/",
            b"/api/v1/users",
            b"/api/v1/users/123",
            b"/api/v1/usersx",
            b"/api/v1/orders/12",
            b"/API/V1/REPORTS/7",
            b"/api/v1/reports/7/x",
            b"/users/the-cache.json",
            b"/users/x.html",
            b"/nowhere/users/1",
            b"abcdefghijklmnopqrstuvwxyz",
            b"abcdefghijklmnopqrstuvwxyZ",
            b"abcdefgh",
            b"a",
            b"xyz",
        ];
        let d = MatchOptions::default();
        let partial = MatchOptions::with_options(PARTIAL_SOFT);
        for (p, opts, has) in patterns {
            let re = compile(p, opts);
            let gate = re.program().gate();
            let q = driver::QuickGate::of(gate);
            assert_eq!(q.is_some(), has, "{}: a copy", String::from_utf8_lossy(p));
            let Some(q) = q else { continue };
            let mut ruled = 0;
            for s in subjects {
                let mut longer = s.to_vec();
                longer.extend_from_slice(b"/tail/of/the/path");
                for s in [s, &longer[..]] {
                    if q.rejects(s, 0, &d) {
                        ruled += 1;
                        assert!(
                            gate.rejects(s, 0, &d),
                            "{}: on {s:?}, the gate",
                            String::from_utf8_lossy(p)
                        );
                        assert!(
                            !matches(&re, s, &d),
                            "{}: on {s:?}, a match",
                            String::from_utf8_lossy(p)
                        );
                    }
                    assert!(
                        !q.rejects(s, 0, &partial),
                        "{}: partial, on {s:?}",
                        String::from_utf8_lossy(p)
                    );
                }
            }
            assert!(
                ruled > 0,
                "{}: rules nothing out",
                String::from_utf8_lossy(p)
            );
        }
    }

    /// The router's patterns are told apart from the second chunk on: a
    /// path of another area is ruled out by the copy.
    #[test]
    fn the_copy_tells_the_routes_apart() {
        let d = MatchOptions::default();
        let re = compile(br"^/api/v1/users/(?<id>\d+)$", 0);
        let q = driver::QuickGate::of(re.program().gate()).unwrap();
        assert!(q.rejects(b"/api/v1/orders/123", 0, &d));
        assert!(
            q.rejects(b"/api/v1/users", 0, &d),
            "shorter than the minimum length"
        );
        assert!(!q.rejects(b"/api/v1/users/123", 0, &d));
        assert!(
            !q.rejects(b"/api/v1/users/abc", 0, &d),
            "past the copied chunks: the gate's"
        );
        let mut low = d;
        low.limits.match_limit = 1;
        assert!(
            !q.rejects(b"/api/v1/orders/123", 0, &low),
            "a match limit below LEAD_LIMIT"
        );
        let mut off = d;
        off.limits.offset_limit = 4;
        assert!(
            !q.rejects(b"/api/v1/orders/123", 0, &off),
            "an offset limit"
        );
    }
}
